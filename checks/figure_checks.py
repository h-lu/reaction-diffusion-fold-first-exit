"""Independent numerical and coordinate checks for the illustrations.

The first check constructs (C.1) by differentiating the full equilibrium
along its reduced path. The second evaluates the polynomial products by
Fourier convolution and integrates with BDF, using inner time. Neither
check imports the physical or the stationary solver in dynamic.py.
No estimates from numerical samples are used as bounds in the proofs.
"""
from fractions import Fraction as F
from pathlib import Path
import json
import math
import re

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import root
from scipy.special import airy
from scipy.optimize import brentq

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "output"
FIG = ROOT / "figures"


def require(test, message):
    if not test:
        raise RuntimeError(message)


def read(name):
    return json.loads((OUT / f"{name}.json").read_text())


def reduced_check(d):
    # Work on a different, still exact grid with b and z both outputs.
    n = 12
    freq = np.arange(n)
    grid = math.pi*(.5+np.arange(4*n))/(4*n)
    basis = math.sqrt(2)*np.cos(np.outer(grid, freq))
    basis[:, 0] = 1.
    project = basis.T / (4*n)
    eigenvalues = freq**2
    entry = np.zeros(n)
    entry[:3] = [.04, -.023, .006]

    def field(u):
        x = basis @ u
        return project @ (x**2+.8*x**3)-eigenvalues*u

    def linearization(u):
        x = basis @ u
        return project @ ((2*x+2.4*x**2)[:, None]*basis)-np.diag(eigenvalues)

    def drift(u, v):
        velocity = project @ ((1+60*(basis @ u))*(basis @ v)**2)-eigenvalues*v
        velocity[0] = -1
        return velocity

    guess = np.zeros(n)
    guess[0] = -.22
    start = root(lambda u: field(u)-entry, guess, jac=linearization, tol=2.e-13)
    residual = np.linalg.norm(field(start.x)-entry, np.inf)
    require(residual < 2.e-14, "Initial equilibrium residual")

    # d(Delta u+u^2+.8u^3)/da = V dtheta/da, with du_0/da = 1.
    # Integrate theta and the high components of u, rather than those of v.
    def tangent(a, state):
        u = np.r_[a, state[1:]]
        L = linearization(u)
        return np.linalg.solve(np.column_stack([drift(u, field(u)), -L[:, 1:]]), L[:, 0])

    def event(a, state):
        return tangent(a, state)[0]

    event.direction, event.terminal = -1, True
    sol = solve_ivp(tangent, (start.x[0], .02), np.r_[0., start.x[1:]],
                    events=event, method="DOP853", dense_output=True,
                    rtol=8.e-14, atol=4.e-17)
    require(sol.status == 1, "Independent reduced fold")
    T = sol.y[0, -1]
    ustar = np.r_[sol.t[-1], sol.y[1:, -1]]
    vstar = field(ustar)
    eigen, vectors = np.linalg.eigh(linearization(ustar))
    phi = vectors[:, -1]/vectors[0, -1]
    curvature = np.mean((1+2.4*(basis @ ustar))*(basis @ phi)**3)/(phi @ phi)
    speed = -(phi @ drift(ustar, vstar))/(phi @ phi)
    zeta = brentq(lambda x: airy(-x)[0], 2.0, 2.6, xtol=2.e-15)
    delay = zeta/(curvature*speed)**(1/3)
    errors = dict(initial_residual=residual, a0=abs(start.x[0]-d["a0"]),
                  fold_a=abs(ustar[0]-d["a_star"]), fold_time=abs(T-d["T"]),
                  terminal_clock=abs(T+vstar[0]-.04), kernel=abs(eigen[-1]),
                  D=abs(delay-d["D"]))
    require(max(errors.values()) < 5.e-12 and eigen[-2] < -.5, "Fold or delay")
    points = np.asarray(d["branch"])
    require(len(points) == 73, "Reduced path count")
    errors["reduced_x"] = max(abs(1000*(sol.sol(points[:, 1])[0]-T)-points[:, 0]))
    require(errors["reduced_x"] < 1.e-9, "Reduced branch abscissas")
    return start.x, entry, T, {k: float(v) for k, v in errors.items()}


def projected_products(u, v):
    """Convolve full even series before projecting, including in the cubic."""
    def even(f):
        side = f[1:]/np.sqrt(2.)
        return np.r_[side[::-1], f[0], side]

    def crop(c):
        centre = len(c)//2
        return np.r_[c[centre], math.sqrt(2.)*c[centre+1:centre+len(u)]]

    cu, cv = even(u), even(v)
    uu, vv = np.convolve(cu, cu), np.convolve(cv, cv)
    return crop(uu)+.8*crop(np.convolve(uu, cu)), crop(vv)+60*crop(np.convolve(cu, vv))


def full_check(path, u0, w, T):
    eta = path["eta"]
    n = len(w)
    mu = np.arange(n)**2

    def ode(s, y):
        u = y[:n]
        v = np.r_[.04-T-eta**2*s, y[n:]]
        f, g = projected_products(u, v)
        return np.r_[(f-v-mu*u)/eta, eta**2*(g-mu*v)[1:]]

    def stop(s, y):
        return y[0]-.12

    stop.direction, stop.terminal = 1, True
    sol = solve_ivp(ode, (-T/eta**2, 4), np.r_[u0, w[1:]],
                    method="BDF", events=stop, dense_output=True, rtol=8e-13, atol=1e-16)
    require(sol.status == 1 and max(sol.y[0, :-1]) < .12, "Independent first hit")
    end = sol.t[-1]
    speed = eta*ode(end, sol.y[:, -1])[0]
    te = T+eta**2*end
    event_difference = abs(end-path["scaled_delay"])
    require(abs(sol.y[0, -1]-.12) < 1e-10 and speed > 0 and abs(speed-path["event_speed"]) < 1e-8
            and abs(.04-te-path["event_b"]) < 2.e-10 and event_difference < 3.e-7,
            "Independent crossing or delay")
    x, a = np.asarray(path["points"]).T
    require(np.all(np.diff(x)>0) and abs(x[0]+.5) < 1e-14 and
            abs(x[-1]-path["event_x"]) < 1e-14, "Displayed interval")
    # Use the last value if the two independently computed endpoints differ.
    sampled = sol.sol(np.minimum(x/(1000*eta**2), end))[0]
    gap = float(max(abs(a-sampled)))
    require(gap < 1e-7, "Comparison on the plotted path")
    # A second, denser interpolation test using the independent path.
    xx = np.concatenate([np.linspace(l, r, 18) for l, r in zip(x[:-1], x[1:])])
    alt = sol.sol(np.minimum(xx/(1000*eta**2), end))[0]
    mm = float(max(abs(alt-np.interp(xx, x, a)))*44.5/.175)
    require(mm < .007, "Plot sampling resolution")
    return dict(eta=eta, scaled_BDF=float(end), scaled_change=float(event_difference),
                max_mean_change=gap, max_sampled_chord_gap_mm=mm, nodes=len(x),
                event_speed_BDF=float(speed), first_hit_b_BDF=float(.04-te))


def plotted_coordinates(stem):
    src = (FIG / (stem+".tikz")).read_text()
    return [np.array([(float(x), float(y)) for x, y in
                      re.findall(r"\((-?[\d.]+),(-?[\d.]+)\)", block)])
            for block in re.findall(r"plot coordinates \{(.*?)\};", src, re.S)]


def check_picture(d):
    u0, w, T, red = reduced_check(d)
    paths = [full_check(path, u0, w, T) for path in d["trajectories"]]
    require([r["eta"] for r in paths] == [.01, .02] and
            paths[0]["first_hit_b_BDF"] > 0 > paths[1]["first_hit_b_BDF"], "Mean signs")
    reference = read("dynamic")[0]
    coefficient = reference["coefficients"]
    require(reference["N"] == d["rank"] == 12 and d["grid"] == 37
            and d["L"] == math.pi and d["b0"] == .04 and d["rho"] == .12
            and [d["z1"], d["z2"]] == [-.023, .006], "Figure 2 parameters")
    rows = sorted(reference["rows"][:6], key=lambda r: r["eta"])
    for (eta, val), row in zip(d["events"], rows, strict=True):
        require(eta == row["eta"] and abs(val-row["time_after_contact"]*eta) < 1.e-13,
                "Scaled data in Figure 2(b)")
        require(abs(val-coefficient["D"]-eta*(coefficient["J"]*math.log(1/eta)
                        +coefficient["CT"]+row["err_T"])) < 1.e-12, "Residual sign")
    a, b, c, q = plotted_coordinates("passage")
    errs = []
    for plot, source in [(a, d["trajectories"][1]["points"]),
                         (b, d["trajectories"][0]["points"]), (c, d["branch"])]:
        x, y = np.asarray(source).T
        target = np.column_stack(((2*x+1)*10.45/3, (y+.035)*4.45/.175))
        errs.append(float(np.max(abs(plot-target))))
    eta = np.exp(np.linspace(np.log(.0005), np.log(.02), 121))
    line = coefficient["D"]+eta*(coefficient["CT"]-coefficient["J"]*np.log(eta))
    q_target = np.column_stack((np.linspace(0, 10.45, 121), 2.55*(line-2.14)/.22))
    errs.append(float(np.max(abs(q-q_target))))
    art = (FIG / "passage.tikz").read_text()
    for row in rows:
        x = 10.45*math.log(2000*row["eta"])/math.log(40)
        y = 2.55*(row["scaled"]-2.14)/.22
        require(f"({x:.5f},{y:.5f})" in art, "Missing delay symbol")
    for time in [1000*(.04-T), *(1000*p["eta"]**2*p["scaled_BDF"] for p in paths)]:
        require(f"{time:.3f}" in art, "First-passage annotation")
    require(max(errs) <= 5.01e-6, "Inconsistent conversion to cm")
    return dict(reduced=red, full=paths, max_plot_roundoff_cm=max(errs))


def check_scales(d):
    require(d["h"] == 1 and d["d"] == 2, "Exponents")
    # Compare the two tests of (2.22) directly with the displayed boundary.
    for i in range(1, 61):
        p = F(i, 120)
        for j in range(1, 41):
            g = F(j, 12)
            rate = min(d["slow_slope"]*p, 1+d["fast_slope"]*p)
            margin = min(p-g/8, p-(g-1)/4)
            require((rate>g) == (margin>0) and (rate==g) == (margin==0), "Target regions")
    require(d["balance"] == [.25, 2] and d["thresholds"] == [[1/12, 2/3], [1/8, 1]],
            "Critical exponents")
    art = (FIG / "powers.tikz").read_text()
    for p, g in [(1/12, 2/3), (1/8, 1), (.25, 2), (.5, 3), (.425, 3.4), (0, 1)]:
        require(f"({20.8*p:.5f},{1.65*g:.5f})" in art, "Exponent coordinates")
    return dict(rational_pairs=2400, scales=["1/12", "1/8", "1/4"])


def check_heat(d):
    require([d["N"], d["m"], d["eps"], d["cutoff"]] == [6, 2, .01, 5.5], "Heat example")
    # Integrate on a cosine grid which resolves both the cross and sum terms.
    j = np.arange(18)
    cos = np.sqrt(2)*np.cos(np.outer((np.arange(128)+.5)*math.pi/128, j))
    cos[:, 0] = 1
    changes = []
    for name, vals in [("input", cos[:, 6]+cos[:, 8]), ("product", cos[:, 6]*cos[:, 8])]:
        coeff = np.zeros(len(j))
        for freq, value in d[name]:
            coeff[freq] = value
        changes.append(float(max(abs(cos.T @ vals/128-coeff))))
    x, a, b = np.asarray(d["heat"]).T
    require(max(changes) < 1.e-14 and np.allclose(x, np.logspace(-1, 3, 161), rtol=3e-15)
            and max(abs(a-np.exp(-x))) < 2.e-15 and max(abs(b-np.exp(-x/100))) < 2.e-15,
            "Spatial and temporal factors")
    errs = []
    for plot, y in zip(plotted_coordinates("modes"), (a, b), strict=True):
        expected = np.column_stack((1.16*(1+np.log10(x)), 3.19*y))
        errs.append(float(np.max(abs(plot-expected))))
    require(max(errs) <= 5.01e-6, "Heat coordinates")
    return dict(max_cosine_error=max(changes), heat_points=2*len(x), max_plot_roundoff_cm=max(errs))


def appendix():
    pair = read("pair")
    worst = max(pair["rows"], key=lambda row: row["alternate_change"])
    first = worst["alternate_change"]
    second = first/abs(pair["predicted"]["response"])
    moment = max(r["quadrature_change"]/abs(r["moment"])
                 for r in read("orders")["rows"] if "quadrature_change" in r)
    require(worst["N"] == 48 and f"{first:.2e}" == "5.34e-14"
            and f"{second:.2e}" == "3.40e-12" and first < 1e-12 < second and moment < 1e-10,
            "Check both denominators against Appendix C.2")
    return dict(N=worst["N"], normalized=first, ratio=second, relative_moment=moment)


if __name__ == "__main__":
    figures = read("figures")
    report = dict(passage=check_picture(figures["passage"]), powers=check_scales(figures["powers"]),
                  modes=check_heat(figures["modes"]), appendix=appendix())
    text = json.dumps(report, indent=2, allow_nan=False)
    (ROOT / "build").mkdir(exist_ok=True)
    (ROOT / "build" / "figure-checks.json").write_text(text+"\n")
    print(text)
