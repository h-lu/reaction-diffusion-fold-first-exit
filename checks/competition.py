"""Two limits of the normalized first slow coefficient for g=u*v^2.

This file compares a formula from the frozen orbit, the mixed variation
of the positive-epsilon equations, and a nonlinear Galerkin integration.
All frequencies and derivatives refer to the normalized real cosine basis.
"""
from pathlib import Path
import json
import math

import numpy as np
from scipy.integrate import quad, solve_ivp

from dynamic import Model, ZETA


ROOT = Path(__file__).resolve().parents[1]
B0, RHO, INLET, ALPHA = .04, .12, -.18, .03
L1 = math.exp(quad(lambda b: -1-2*b*math.sqrt(b)-b*b/(1+2*math.sqrt(b)),
                   0, B0, epsabs=1.e-14, epsrel=1.e-13)[0])


def predicted(rate):
    # The ratio (a+sqrt(b0))/(a-sqrt(b0)) decays as exp(-2 sqrt(b0) t).
    c = math.sqrt(B0)
    r0 = (INLET+c)/(INLET-c)

    def integrand(x):
        ratio = r0*math.exp(-2*c*x/rate)
        return -math.exp(-2*x)*c*(1+ratio)/(1-ratio)

    return L1*math.sqrt(2)*quad(integrand, 0., np.inf, epsabs=1.e-14,
                                epsrel=1.e-13)[0]


def event_solve(eps, initial, rhs, jac, tol, atol, method):
    """Retain absolute fast time in the entrance layer and recentre at b=0."""
    mid = B0/(2*eps)

    def event(t, state):
        return state[0]-RHO

    event.direction, event.terminal = 1, True
    state = initial
    for intercept, start, stop in ((B0, 0., mid), (0., -mid, (ZETA+3)/eps**(1/3))):
        def system(t, y):
            return rhs(intercept-eps*t, y)

        def derivative(t, y):
            return jac(intercept-eps*t, y)

        answer = solve_ivp(system, (start, stop), state, events=event, method=method,
                           jac=None if jac is None else derivative, rtol=tol, atol=atol)
        if not answer.success:
            raise RuntimeError(answer.message)
        if answer.status == 1:
            end = answer.y_events[0][0]
            speed = system(answer.t_events[0][0], end)[0]
            if speed <= 0 or abs(end[0]-RHO) > 2.e-11:
                raise ValueError("Incorrect section crossing")
            return end, float(speed)
        state = answer.y[:, -1]
    raise ValueError("Missing level crossing")


def mixed(N, rate, method="Radau", tolerance=2.e-9):
    """Mixed derivative of v_1 at a homogeneous input times N^2."""
    mu, nu = N*N, (N+1)**2
    eps = rate/mu

    def rhs(b, data):
        # x,y are the two fast variations multiplied by their eigenvalues.
        # r,s are the mixed variations of the low fields multiplied by mu.
        a, x, z, y, w, r, s = data
        src_u = math.sqrt(2)*x*y/nu
        src_v = math.sqrt(2)*mu*(a*z*w+b*(x*w/mu+y*z/nu))
        return np.array([a*a-b, (-mu+2*a)*x-mu*z, eps*((-mu+2*a*b)*z+b*b*x/mu),
                         (-nu+2*a)*y-nu*w, eps*((-nu+2*a*b)*w+b*b*y/nu),
                         (-1+2*a)*r-s+src_u, eps*((-1+2*a*b)*s+b*b*r+src_v)])

    start = [INLET, 0., 1., 0., 1., 0., 0.]
    end, speed = event_solve(eps, start, rhs, None, tolerance, tolerance*1.e-4, method)
    return float(end[-1]), speed


def nonlinear(N, rate, rank, tolerance):
    """Integrate every coefficient at the reference rank including N,N+1."""
    mu = N*N
    eps = rate/mu
    amplitude = ALPHA/math.sqrt(1+mu)
    model = Model(rank, cubic=0., gain=1., intercept=0.)
    V, P, modes = model.V[:, 1:], model.P[1:], model.mu[1:]
    start = np.zeros(2*rank-1)
    start[0] = INLET
    start[rank+N-1:rank+N+1] = 1.

    def rhs(b, data):
        a, y, z = data[0], data[1:rank], data[rank:]
        ug, vg = V@y, V@z
        da = a*a-b+amplitude**2*(y@y)
        dy = (-modes+2*a)*y-z+amplitude*(P@(ug*ug))
        fluct = 2*b*ug*vg+(a+amplitude*ug)*vg**2
        dz = eps*((-modes+2*a*b)*z+b*b*y+amplitude*(P@fluct))
        return np.r_[da, dy, dz]

    def jac(b, data):
        u = np.r_[data[0], amplitude*data[1:rank]]
        v = np.r_[b, amplitude*data[rank:]]
        A = model.lin(u)
        D, E = model.slow_lin(u, v)
        A[0, 1:] *= amplitude
        A[1:, 0] /= amplitude
        D[1:, 0] /= amplitude
        return np.block([[A, -model.I[:, 1:]], [eps*D[1:], eps*E[1:, 1:]]])

    atol = np.full_like(start, tolerance*1.e-5)
    atol[[1, rank]] = tolerance*amplitude/mu
    end, speed = event_solve(eps, start, rhs, jac, tolerance, atol, "Radau")
    return float(end[rank]*mu/amplitude), speed


def main():
    rates = [.002, .01, .05, .2, 1., 5., 25.]
    rows = []
    for N in [128, 512, 2048]:
        for rate in rates:
            val, speed = mixed(N, rate)
            alt, _ = mixed(N, rate, "BDF", 3.e-10)
            target = predicted(rate)
            print(N, rate, val, alt-val, val/target, flush=True)
            rows.append(dict(N=N, rate=rate, eps=rate/N**2, prediction=target,
                             scaled=val, ratio=val/target, speed=speed,
                             method_change=abs(alt-val)))
    direct = []
    for N, rate in [(32, .01), (32, .2), (32, 1.), (64, .2)]:
        val, speed = nonlinear(N, rate, N+6, 2.e-9)
        alt, _ = nonlinear(N, rate, 2*N+4, 3.e-10)
        var, _ = mixed(N, rate)
        print("nonlinear", N, rate, val, alt, var, flush=True)
        direct.append(dict(N=N, rate=rate, reference=N+6, refined_rank=2*N+4,
                           scaled=val, refined=alt, mixed=var, speed=speed,
                           change=abs(alt-val), difference=abs(alt-var)))
    curve = [[float(x), predicted(x)] for x in np.geomspace(.001, 50, 161)]
    out = dict(b0=B0, rho=RHO, inlet=INLET, amplitude=ALPHA, l1=L1,
               eps_first=-L1*math.sqrt(B0/2), rank_first=L1*INLET/math.sqrt(2),
               rows=rows, nonlinear=direct, curve=curve)
    (ROOT/"output"/"competition.json").write_text(
        json.dumps(out, indent=2, allow_nan=False)+"\n")


if __name__ == "__main__":
    main()
