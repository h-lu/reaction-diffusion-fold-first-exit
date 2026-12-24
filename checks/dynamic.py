"""Independent numerical reconstruction of all coefficients of a finite-rank passage.

The slow mean b=b0-eps*t is imposed exactly. Products use a cosine grid
integrating every needed projected polynomial exactly in exact arithmetic.
Numerical comparisons are diagnostics, not rigorous enclosures.
"""
from __future__ import annotations
from pathlib import Path
from types import SimpleNamespace
import json

import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq
from scipy.special import airy, ai_zeros

ROOT = Path(__file__).resolve().parents[1]
ZETA = -ai_zeros(1)[0][0]


class Model:
    def __init__(self, n, cubic=0.8, gain=60.0, intercept=1.0,
                 b0=0.04, rho=0.12, z1=-0.023, z2=0.006, *, grid=None):
        self.n = n
        self.cubic, self.gain, self.intercept = cubic, gain, intercept
        self.b0, self.rho = b0, rho
        self.mu = np.arange(n, dtype=float)**2
        self.z0 = np.zeros(n-1)
        self.z0[:2] = [z1, z2]
        if grid is None:
            grid = 3*n+1
        if 2*grid <= 4*(n-1):
            raise ValueError('The midpoint grid must integrate the tested cubic exactly')
        t = np.pi*(np.arange(grid)+.5)/grid
        self.V = np.sqrt(2)*np.cos(np.outer(t, np.arange(n)))
        self.V[:, 0] = 1
        self.P = self.V.T / grid
        self.I = np.eye(n)

    def mult(self, values):
        return (self.P * values) @ self.V

    def fast(self, u):
        y = self.V @ u
        return -self.mu*u + self.P @ ((1+self.cubic*y)*y*y)

    def lin(self, u):
        y = self.V @ u
        return self.mult(2*y+3*self.cubic*y*y) - np.diag(self.mu)

    def slow(self, u, v):
        x, y = self.V @ u, self.V @ v
        ans = -self.mu*v+self.P @ ((self.intercept+self.gain*x)*y*y)
        ans[0] = -1
        return ans

    def slow_lin(self, u, v):
        x, y = self.V @ u, self.V @ v
        return (self.mult(self.gain*y*y),
                self.mult(2*(self.intercept+self.gain*x)*y)-np.diag(self.mu))

    def equilibrium(self, a, z):
        # Stationary mean-zero equation, with slow mean b as an output.
        u = np.r_[a, -z/(self.mu[1:]-2*a)]
        for _ in range(16):
            res = self.fast(u)[1:]-z
            L = self.lin(u)
            if np.max(np.abs(res)) < 1e-16:
                break
            u[1:] -= np.linalg.solve(L[1:, 1:], res)
        else:
            raise RuntimeError(f"elliptic solve did not converge at a={a}: {res}")
        phi = np.r_[1., np.linalg.solve(L[1:, 1:], -L[1:, 0])]
        ba = L[0] @ phi
        # Since L is symmetric, B_z[z']=-phi_high dot z'.
        v = np.r_[self.fast(u)[0], z]
        vel = self.slow(u, v)
        speed = 1 - phi[1:] @ vel[1:]
        return SimpleNamespace(a=a, u=u, v=v, L=L, phi=phi, ba=ba,
                               vel=vel, speed=speed, k=-ba/speed)


def reduce(model: Model, tol=1e-13):
    """Use fast mean as independent coordinate to avoid a singular endpoint."""
    eq = model.equilibrium
    a0 = brentq(lambda a: eq(a, model.z0).v[0]-model.b0,
                -.35, -.10, xtol=3e-16, rtol=1e-15)
    inlet = eq(a0, model.z0)

    def rhs(a, z):
        e = eq(a, z)
        return e.k*e.vel[1:]

    def event(a, z):
        return eq(a, z).ba

    event.direction, event.terminal = 1, True
    sol = solve_ivp(rhs, (a0, .025), model.z0, rtol=tol, atol=tol*.0003,
                    dense_output=True, method="DOP853", events=event)
    if sol.status != 1:
        raise RuntimeError(sol.message)
    af = sol.t[-1]
    f = eq(af, sol.y[:, -1])
    f.a0, f.inlet, f.path = a0, inlet, sol.sol
    f.T = model.b0-f.v[0]
    f.defect = max(np.max(abs(f.L @ f.phi)), np.max(abs(model.fast(f.u)-f.v)))
    return f


def jets(m: Model, f):
    """Compute the frozen scalar derivatives from the equilibrium and kernel."""
    phi, L, v, u = f.phi, f.L, f.v, f.u
    P, V = m.P, m.V
    M = phi @ phi
    phi_grid = V @ phi
    fuu = 2 + 6*m.cubic*(V @ u)
    u2 = P @ (fuu*phi_grid**2)
    kappa = .5*(phi @ u2)/M
    av = -phi/M
    nu = av @ f.vel
    # h2=U_aa, q=U_v[velocity_*] have zero mean.
    def solve_zero(b):
        out = np.r_[0., np.linalg.solve(L[1:, 1:], b[1:])]
        if max(abs(L @ out - b)) > 2e-12:
            raise RuntimeError("kernel compatibility test failed")
        return out

    h2 = solve_zero(2*kappa*phi-u2)
    q = solve_zero(nu*phi+f.vel)
    cubic = (phi @ (P @ (3*fuu*phi_grid*(V @ h2)
                              +6*m.cubic*phi_grid**3)-6*kappa*h2))/(6*M)
    mixed = (phi @ (P @ (fuu*phi_grid*(V @ q))-nu*h2))/M
    chi = -(phi @ q)/M
    g_u, _ = m.slow_lin(u, v)
    psi = g_u @ phi
    psi[0] = 0
    lam = (kappa*nu)**(1/3)
    jminus = av @ psi/(2*kappa*nu)
    J = jminus-cubic/kappa**2
    return SimpleNamespace(k=kappa, nu=nu, av=av, c=cubic, mixed=mixed,
                           chi=chi, psi=psi, h2=h2, lam=lam, D=ZETA/lam,
                           Jin=jminus, J=J, Y=J*f.vel+psi/(2*kappa))


def incoming(m, f, j, tol=3e-11, distance=1e-7):
    """Bounded part of p. Time and stationary derivatives are evaluated in a."""
    def rhs(a, p):
        e = m.equilibrium(a, f.path(a))
        # U_v[0,p] by elimination of the lower-right block.
        theta_a = e.k
        p0 = np.linalg.solve(e.L[1:, 1:], p)
        da = (e.phi[1:] @ p)/e.ba
        up = np.r_[da, p0+e.phi[1:]*da]
        dz = np.linalg.solve(e.L[1:, 1:], e.vel[1:])
        ktimes_du = e.phi + np.r_[0., theta_a*dz]
        # k R_1 = L^{-1} (k U_v[V]), solved using the Schur complement.
        rad = (e.phi @ ktimes_du)/e.ba
        kr = e.phi*rad + np.r_[0., np.linalg.solve(e.L[1:, 1:], ktimes_du[1:])]
        gu, gv = m.slow_lin(e.u, e.v)
        return gu[1:] @ (theta_a*up+kr) + theta_a * (gv[1:, 1:] @ p)

    # r=log(a_*-a) from log(a_*-a0) downwards.
    def log_rhs(r, p):
        d = np.exp(r)
        return -d * rhs(f.a-d, p)

    sol = solve_ivp(log_rhs, (np.log(f.a-f.a0), np.log(distance)),
                    np.zeros(m.n-1), rtol=tol, atol=tol*.02, method="DOP853",
                    dense_output=True)
    if not sol.success:
        raise RuntimeError(sol.message)
    # Extrapolate the intercept using d, d log d and d^2.
    d = distance*np.array([1., 2., 4., 8.])
    vals = sol.sol(np.log(d)).T
    vals -= np.outer(np.log(j.k/j.nu*d*d), j.psi[1:]/(4*j.k))
    ratio = d/distance
    design = np.array([np.ones(4), ratio, ratio*np.log(ratio), ratio**2]).T
    return np.r_[0., np.linalg.solve(design, vals)[0]]


def airy_part(f, j, pstar):
    # Remove the logarithmic pole by integration on r=D-s.
    Aip = airy(-ZETA)[1]
    denom = (j.lam*Aip)**2/j.k
    residue = j.c/j.k**2
    def integrand(r):
        s = j.D-r
        ai, aip = airy(-j.lam*s)[:2]
        W = j.lam/j.k*aip/ai
        Pinner = pstar - j.psi/j.k*np.log(2*np.sqrt(np.pi)*j.lam**.25*ai)
        value = j.c*W**3+s*W*j.mixed+j.av @ Pinner+j.chi
        return value*ai*ai/denom

    regular = quad(lambda r: integrand(r)-residue/r, 2e-5, 1.,
                   epsabs=1e-10, epsrel=1e-10)[0]
    regular += quad(integrand, 1., j.D+16/j.lam, epsabs=1e-11, epsrel=1e-11)[0]
    CA = -regular-residue*np.log(j.k)
    pA = pstar-j.psi/j.k*np.log(2*np.sqrt(np.pi)*j.lam**1.25*abs(Aip)/j.k)
    return CA, pA


def outgoing(m, f, j, tol=4e-12, step=.001, history=43.):
    # Integrate from y=step/2 and discard the initial layer up to y=step.
    def rhs(t, arr):
        u = arr[:m.n]
        return np.r_[m.fast(u)-f.v, m.slow(u, f.v)-f.vel]

    def jac(t, arr):
        u = arr[:m.n]
        J = np.zeros((2*m.n, 2*m.n))
        J[:m.n, :m.n] = m.lin(u)
        J[m.n+1:, :m.n] = m.slow_lin(u, f.v)[0][1:]
        return J

    def section(t, arr):
        return arr[0]-m.rho

    section.terminal = True
    section.direction = 1
    initial = f.u+(step/2)*f.phi+(.5*(step/2)**2)*j.h2
    sol = solve_ivp(rhs, (0., 4/step), np.r_[initial, np.zeros(m.n)],
                    method="Radau", jac=jac, dense_output=True, events=section,
                    atol=tol*1e-4, rtol=tol)
    if sol.status != 1:
        raise RuntimeError(sol.message)
    te = sol.t[-1]
    ys = step*np.array([1., 1.5, 2., 3., 5.])
    delta = np.array([te-brentq(lambda t: sol.sol(t)[0]-f.a-y, 0., te) for y in ys])
    start_t = te-delta
    outgoing_time = delta - 1/(j.k*ys)-j.c/j.k**2*np.log(ys)
    outgoing_v = (sol.y[m.n:, -1, None]-sol.sol(start_t)[m.n:]).T
    outgoing_v += np.outer(np.log(ys), j.psi/j.k)
    fit = np.polynomial.polynomial.polyfit
    Ct = fit(ys/step, outgoing_time, 3)[0]
    Cv = fit(ys/step, outgoing_v, 3)[0]

    # Transport the frozen graph slope and the stable correction only along
    # the last bounded fast segment. Earlier normal errors decay exponentially.
    def vari(t, data):
        u = sol.sol(t)[:m.n]
        du = m.fast(u)-f.v
        tangent = du[1:]/du[0]
        proj = m.I[1:] - np.outer(tangent, m.I[0])
        Ls = proj @ m.lin(u)[:, 1:]
        vv = data.reshape(m.n-1, m.n+1)
        result = Ls @ vv
        result[:, :-1] -= proj
        result[:, -1] -= vv[:, :-1] @ m.slow(u, f.v)
        return result.ravel()

    vs = solve_ivp(vari, (te-history, te), np.zeros((m.n-1)*(m.n+1)),
                   method="DOP853", atol=tol*.2, rtol=tol*4)
    if not vs.success:
        raise RuntimeError(vs.message)
    final = vs.y[:, -1].reshape(m.n-1, m.n+1)
    return SimpleNamespace(co=Ct, vo=Cv, Dv=final[:, :-1], stable=final[:, -1],
                           u=sol.y[:m.n, -1], fit_error=abs(
                               Ct-fit(ys/step, outgoing_time, 2)[0]))


def coefficients(m: Model, coarse=False):
    f = reduce(m, tol=7e-13 if coarse else 5e-14)
    j = jets(m, f)
    pstar = incoming(m, f, j, distance=5e-7 if coarse else 1e-7)
    CA, pA = airy_part(f, j, pstar)
    o = outgoing(m, f, j, tol=2e-11 if coarse else 4e-12,
                 step=.0018 if coarse else .001, history=33 if coarse else 43)
    CT = CA+o.co
    Cv = CT*f.vel+pA+o.vo
    Cu = np.r_[0., o.Dv @ Cv+o.stable]
    return SimpleNamespace(f=f, j=j, o=o, pstar=pstar, CA=CA,
                           CT=CT, Cv=Cv, Cu=Cu)


def physical_section(m: Model, co, eta, method="Radau", tol=2e-11):
    """Integrate original fast time measured from the reduced contact."""
    eps = eta**3
    f, j = co.f, co.j
    def rhs(t, arr):
        u, z = arr[:m.n], arr[m.n:]
        v = np.r_[f.v[0]-eps*t, z]
        return np.r_[m.fast(u)-v, eps*m.slow(u, v)[1:]]

    def jac(t, arr):
        u, z = arr[:m.n], arr[m.n:]
        v = np.r_[f.v[0]-eps*t, z]
        gu, gv = m.slow_lin(u, v)
        return np.block([[m.lin(u), -m.I[:, 1:]],
                         [eps*gu[1:], eps*gv[1:, 1:]]])

    def section(t, arr):
        return arr[0]-m.rho

    section.terminal = True
    section.direction = 1
    sol = solve_ivp(rhs, (-f.T/eps, (j.D+2.)/eta),
                    np.r_[f.inlet.u, m.z0], method=method, events=section,
                    jac=jac, rtol=tol, atol=tol*1e-4)
    if sol.status != 1:
        raise RuntimeError(sol.message)
    te, ue, ze = sol.t[-1], sol.y[:m.n, -1], sol.y[m.n:, -1]
    ve = np.r_[f.v[0]-eps*te, ze]
    speed = rhs(te, sol.y[:, -1])[0]
    if abs(ue[0]-m.rho) > 1e-11 or speed <= 0:
        raise RuntimeError("Section event or crossing check failed")
    return te, ue, ve, speed, len(sol.t)-1


def physical(m: Model, co, eta, method="Radau", tol=2e-11):
    """Report residuals using the event time of the direct integration."""
    eps = eta**3
    f, j = co.f, co.j
    te, ue, ve, speed, steps = physical_section(m, co, eta, method, tol)
    log = np.log(1/eta)
    dv = eta**2*j.D*f.vel+eps*log*j.Y
    du = np.r_[0., co.o.Dv @ dv]
    vcorr = (ve-f.v-dv)/eps
    ucorr = (ue-co.o.u-du)/eps
    norm = lambda x: np.linalg.norm(x*np.sqrt(1+m.mu))
    return dict(eta=eta, eps=eps, N=m.n, time_after_contact=te, scaled=eta*te,
                time_regular=te-j.D/eta-j.J*log,
                err_T=te-j.D/eta-j.J*log-co.CT,
                err_v=norm(vcorr-co.Cv), err_u=norm(ucorr-co.Cu),
                err_Qv=norm(np.r_[0., vcorr[1:]-co.Cv[1:]]),
                mean_defect=abs(ue[0]-m.rho), speed=speed, nsteps=steps)


def summary(co):
    f, j, o = co.f, co.j, co.o
    return dict(fold_a=f.a, T=f.T, residual=f.defect, kappa=j.k, nu=j.nu,
                c=j.c, psi=j.psi.tolist(), pstar=co.pstar.tolist(),
                D=j.D, incoming_log=j.Jin, J=j.J, C_A=co.CA, C_o=o.co,
                CT=co.CT, Cv=co.Cv.tolist(), Cu=co.Cu.tolist(),
                u_exit0=o.u.tolist(), outer_fit_change=o.fit_error)


def run(n=12, coarse=False, refined=False):
    m = Model(n)
    co = coefficients(m, coarse)
    par = summary(co)
    print("rank", n, {k:v for k,v in par.items() if not isinstance(v, list)}, flush=True)
    rows = []
    method = "BDF" if coarse else "Radau"
    tol = 1e-11 if coarse else (1.8e-13 if refined else 3e-12)
    etas = [.02, .01, .005, .002, .001, .0005, .00025, .000125]
    if coarse:
        etas = [.01, .002, .0005]
    if refined:
        etas = [.01, .002, .001, .0005, .00025, .000125]
    for e in etas:
        row = physical(m, co, e, method=method, tol=tol)
        print(*(f"{row[k]:.9g}" for k in ["eta","scaled","time_regular",
                                           "err_T","err_v","err_Qv","err_u"]), flush=True)
        rows.append(row)
    return dict(N=n, coarse=coarse, refined=refined, method=method,
                rtol=tol, coefficients=par, rows=rows)


if __name__ == "__main__":
    checks = [run(), run(16, True), run(16, refined=True)]
    (ROOT/"output"/"dynamic.json").write_text(json.dumps(checks, indent=2)+"\n")
