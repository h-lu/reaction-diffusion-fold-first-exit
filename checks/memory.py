"""Slow memory created by a fast mean change, with H^v=Q(uv^2).

The nonconstant unknown in this script is Z=Qv/epsilon so the coefficient
predicted by the frozen initial transient can be observed directly.
"""
import json
from pathlib import Path

import numpy as np
from scipy.integrate import quad, solve_ivp

from dynamic import Model, ZETA

ROOT = Path(__file__).resolve().parents[1]
B0, RHO, DELTA = .04, .12, .01
MEANS = (-.22, -.18)


def launch(model, mean):
    u = np.zeros(model.n)
    u[:2] = mean, DELTA
    return np.r_[u, np.zeros(model.n-1)]


def fast(model, u):
    # Do not let quadrature round-off in the constant reaction seed high modes.
    high = model.V[:, 1:] @ u[1:]
    value = -model.mu*u + model.P @ (high*high)
    value[0] += u[0]**2
    value[1:] += 2*u[0]*u[1:]
    return value


def frozen(model, mean, tol):
    n = model.n

    def rhs(t, y):
        du = fast(model, y[:n])
        du[0] -= B0
        return np.r_[du, B0**2*y[1:n]]

    def jac(t, y):
        return np.block([[model.lin(y[:n]), np.zeros((n, n-1))],
                         [B0**2*model.I[1:], np.zeros((n-1, n-1))]])

    end = solve_ivp(rhs, (0., 80.), launch(model, mean), method="Radau",
                    jac=jac, atol=tol*1.e-7, rtol=tol)
    if not end.success:
        raise RuntimeError(end.message)
    if np.max(abs(end.y[1:n, -1])) > 5.e-15:
        raise RuntimeError("Check the frozen transient tail")
    return end.y[n, -1]


def passage(model, mean, eta, tol):
    n, eps = model.n, eta**3
    origin = B0 / eps

    def fields(t, y):
        # The entrance transient is integrated in unshifted time.
        b = B0-eps*t if entrance else -eps*t
        return y[:n], np.r_[b, eps*y[n:]]

    def rhs(t, y):
        u, v = fields(t, y)
        b = v[0]
        z = y[n:]
        zg = model.V[:, 1:] @ z
        nonlinear = model.P[1:] @ ((model.V @ u)*zg*(2*b+eps*zg))
        dz = b*b*u[1:] + eps*(nonlinear-model.mu[1:]*z)
        return np.r_[fast(model, u)-v, dz]

    def jac(t, y):
        u, v = fields(t, y)
        su, sv = model.slow_lin(u, v)
        return np.block([[model.lin(u), -eps*model.I[:, 1:]],
                         [su[1:], eps*sv[1:, 1:]]])

    def event(t, y):
        return y[0]-RHO

    event.terminal, event.direction = True, 1
    entrance = True
    absolute = tol*np.r_[np.full(n, 1.e-4), np.full(n-1, 1.e-7)]
    opt = dict(method="Radau", jac=jac, atol=absolute, rtol=tol)
    start = solve_ivp(rhs, (0, 80.), launch(model, mean), **opt)
    if not start.success or origin < 80:
        raise RuntimeError("Initial layer was not completed")
    entrance = False
    sol = solve_ivp(rhs, (80.-origin, (ZETA+2)/eta), start.y[:, -1],
                    events=event, **opt)
    if sol.status != 1 or abs(sol.y[0, -1]-RHO) > 1.e-11:
        raise RuntimeError(sol.message)
    return sol.y[n, -1]


def run(n, etas, tol):
    m = Model(n, cubic=0., gain=1., intercept=0., z1=0., z2=0.)
    lam = np.exp(quad(lambda b: -1-2*b*np.sqrt(b)-b*b/(1+2*np.sqrt(b)),
                      0., B0, epsabs=2.e-15, epsrel=2.e-13)[0])
    seeds = [frozen(m, a, tol) for a in MEANS]
    predicted = lam*(seeds[1]-seeds[0])
    print("N", n, "entrance impulses", seeds, "predicted", predicted, flush=True)
    rows = []
    for eta in etas:
        values = [passage(m, a, eta, tol) for a in MEANS]
        difference = values[1]-values[0]
        rows.append(dict(eta=eta, eps=eta**3, values=values,
                         difference=difference, ratio=difference/predicted))
        print(eta, difference, difference/predicted, flush=True)
    return dict(N=n, b0=B0, rho=RHO, means=MEANS, delta=DELTA, rtol=tol,
                multiplier=lam, impulses=seeds, predicted=predicted, rows=rows)


if __name__ == "__main__":
    reports = [run(8, [.04, .02, .01, .005, .002, .001, .0005], 6.e-11),
               run(12, [.02, .005, .001], 4.e-12)]
    (ROOT/"output"/"memory.json").write_text(json.dumps(reports, indent=2)+"\n")

