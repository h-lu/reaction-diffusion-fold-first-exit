"""Exact algebra checks and comparison of the independently computed data.

All tolerances below are regression thresholds for the sample runs. They
do not certify an infinite-dimensional bound or prove a limiting argument.
"""
from collections import defaultdict
import json
import math
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
COUNT = defaultdict(int)


def require(condition, group, detail):
    if not condition:
        raise AssertionError(f"{group} -- {detail}")
    COUNT[group] += 1


def zero(value, name, group="matching"):
    diff = sp.factor(sp.simplify(value))
    require(diff == 0, group, f"{name}, residual = {diff}")


def matching():
    d, k, nu, eps = sp.symbols("d k nu eps", positive=True)
    c, psi, apsi = sp.symbols("c psi apsi")
    lag = -eps/(4*k*d)
    zero(-2*sp.sqrt(k*nu*d)*lag-eps*sp.sqrt(nu/k)/(2*sp.sqrt(d)),
         "incoming lag coefficient")
    zero(-sp.diff(psi*sp.log(d)/(4*k), d)-psi*lag/eps,
         "sign of the incoming logarithm")
    y, yp, s, x = sp.symbols("y yp s x")
    def airy_der(expr):
        return sp.diff(expr, s)+yp*sp.diff(expr, y)-k*nu*s*y*sp.diff(expr, yp)
    W = -yp/(k*y)
    zero(airy_der(W)-k*W**2-nu*s, "Riccati substitution")
    zero(airy_der(-psi*sp.log(y)/k)-psi*W, "slow inner variation")
    Z, RA = sp.symbols("Z R_A")
    F = k*x*x+nu*s
    inv = -Z/F
    inv_der = (sp.diff(inv, s)+sp.diff(inv, x)*F+sp.diff(inv, Z)*(2*k*x*Z+RA))/F
    zero(inv_der+(nu*inv+RA)/F**2, "variation of the inverse scalar time")
    L, logR, logp = sp.symbols("L log_R log_p")
    jminus = apsi/(2*k*nu)
    zero(nu*jminus-apsi/(2*k), "translation in time")
    zero(-c/k**2*logR-c/k**2*(logp+L-logR)+L*jminus
         - ((jminus-c/k**2)*L-c/k**2*logp), "combined fast log residues")
    zero(-psi*L/(2*k)+psi/k*(logR+logp+L-logR)-psi/k*(logp+L/2),
         "combined slow log residues")
    mu, dm, uv, vv = sp.symbols("mu dm uv vv", positive=True)
    z = sp.symbols("z")
    w = -z/mu
    zero(w*w+uv*w*z+vv*z*z/2-z*z*(mu**-2-uv/mu+vv/2), "fold height")
    zero(sp.limit(1/(k*x**2+c*x**3+dm*x**4)-1/(k*x**2)+c/(k**2*x), x, 0)
         - (c*c/k**3-dm/k**2), "outgoing finite part")
    # The first two terms in the asymptotic logarithmic derivative of Ai
    # solve the two leading powers of the Riccati equation at negative time.
    M = sp.symbols("M", positive=True)
    Wnegative = -sp.sqrt(nu/k)*sp.sqrt(M)-1/(4*k*M)
    zero(-sp.diff(Wnegative, M)-k*Wnegative**2+nu*M+sp.Rational(5,16)/(k*M**2),
         "algebraic Airy tail")


def spatial():
    # Complex coefficients for the normalized cosines. Use Laurent products.
    def basis(j):
        return {0: sp.Integer(1)} if j == 0 else {j: 1/sp.sqrt(2), -j: 1/sp.sqrt(2)}
    def product(l, m, target):
        out = sum(a*b for i, a in basis(l).items() for j, b in basis(m).items()
                  if i+j == target)
        return out*(sp.sqrt(2) if target else 1)
    for N, m in [(8, 1), (15, 3), (41, 7)]:
        zero(product(N,N,0)-1, "normalization", "spatial")
        zero(product(N,N+m,m)-1/sp.sqrt(2), "difference wave", "spatial")
        zero(product(N,N+m,0), "mean of unequal modes", "spatial")
        zero(product(N,N,2*N)-1/sp.sqrt(2), "second harmonic", "spatial")
    n, m = sp.symbols("n m", positive=True)
    zero(sp.limit(sp.sqrt(2)*n*n/(n*n+(n+m)**2), n, sp.oo)-1/sp.sqrt(2),
         "integrated pair", "spatial")
    # The four boundary traces lead to two independent interior tests.
    A, Ap, App, f = sp.symbols("A Ap App f")
    tests = sp.Matrix([[A, App - f*A], [0, 2*Ap]])
    zero(tests.det()-2*A*Ap, "interior test determinant", "spatial")
    b = sp.symbols("b", positive=True)
    h1, hn, hp = (-1/(a+2*sp.sqrt(b)) for a in (1, n**2, (n+1)**2))
    rate = n**2+(n+1)**2-1
    for d, factor, target in [(0, 2, 1), (1, hn+hp, -1),
                              (2, -2*h1*hn*hp, -h1)]:
        zero(sp.limit(n**(2*d+2)*factor/rate, n, sp.oo)-target,
             f"stationary mixed source, d={d}", "spatial")


def rates():
    """Check only the arithmetic used after the analytic bounds are obtained."""
    h, d, t, a, b, v = sp.symbols("h d t a b v", positive=True)
    # Two tail factors in the adjoint pairing. Each additional elliptic
    # response contributes a factor M**(-1), as does the slow heat integral.
    q, eps = sp.symbols("q eps", positive=True)
    slow_bound = q**(-h/2)*q**(-h/2)*q**(-d)/q
    fast_bound = eps*q**(-h/2)*q**(-h/2)/q
    zero(slow_bound+fast_bound-q**(-h-1)*(q**(-d)+eps),
         "sum of the slow and fast bounds", "rates")
    zero((slow_bound-fast_bound).subs(eps, q**(-d)),
         "crossover of the bounds", "rates")
    for idx in range(3):
        # The delay exponent follows by setting gamma = 2/3.
        threshold = 1/(3*(h+idx+1))
        zero(2*(h+idx+1)*threshold-sp.Rational(2, 3),
             f"Airy accuracy in rank, d={idx}", "rates")
    for idx in range(3):
        # h/(h+d+1) - 1/4 is nonnegative for h >= 1 and d <= 2.
        excess = h/(h+idx+1)-sp.Rational(1, 4)
        zero(excess-(3*(h-1)+2-idx)/(4*(h+idx+1)),
             f"coefficient comparison, d={idx}", "rates")
    gamma = sp.symbols("gamma", positive=True)
    zero(2*(h+d+1)*(gamma/(2*(h+d+1)))-gamma, "joint power", "rates")
    # For finer accuracy the slow and fast inputs impose separate rank conditions.
    fast = (gamma-1)/(2*(h+1))
    slow = gamma/(2*(h+d+1))
    zero(2*(h+1)*fast+1-gamma, "fast pair power", "rates")
    zero((fast-slow)*2*(h+1)*(h+d+1)-(d*(gamma-1)-h-1),
         "which cutoff is more demanding", "rates")
    zero((fast-slow).subs(gamma, 1+(h+1)/d), "equal precision thresholds", "rates")
    A, M = sp.symbols("A M", positive=True)
    zero((A**2+A**2)/(2*M)-A**2/M, "normalization by the omitted energy", "rates")
    # The bottleneck powers in the matched expansion, expressed in units of eta.
    loss = sp.Rational(1, 8)
    leading = sp.Rational(3, 2)*loss
    for gain in [1-6*loss, 2*loss, 1-4*loss, sp.Rational(1, 4), 1-loss]:
        require(gain > leading, "rates", f"power available after logarithms: {gain}")
    zero(1+leading/3-sp.Rational(17, 16), "slow-time remainder", "rates")
    # Frozen Riccati solution checked without numerical integration.
    ratio = (a+b)/(a-b)*sp.exp(-2*b*t)
    solution = -b*(1+ratio)/(1-ratio)
    zero(sp.diff(solution,t)-(solution**2-b**2), "frozen entrance", "rates")
    zero(solution.subs(t,0)-a, "fast entrance value", "rates")
    zero(sp.integrate(sp.sqrt(2)*v*sp.exp(-2*t), (t,0,sp.oo))-v/sp.sqrt(2),
         "two endpoints of the crossover integral", "rates")
    # Cancellation of the derivative of the event along the slow velocity.
    normal, speed = sp.symbols("normal speed", nonzero=True)
    zero(normal+speed*(-normal/speed), "differential at the moving section", "rates")
    eta, x0 = sp.symbols("eta x0", positive=True)
    x = sp.Symbol("x", positive=True)
    for power in (1, 2):
        area = sp.integrate(eta**3*x**(-power-2), (x, eta*x0, sp.oo))
        zero(area-eta**(2-power)/((power+1)*x0**(power+1)),
             f"time change on the last segment, weight x^(-{power})", "rates")


def read(name):
    def check_finite(obj):
        if isinstance(obj, dict):
            for value in obj.values():
                check_finite(value)
        if isinstance(obj, list):
            for value in obj:
                check_finite(value)
        if isinstance(obj, float) and not math.isfinite(obj):
            raise ArithmeticError(f"Nonfinite result in {name}")

    record = json.loads((ROOT / "output" / (name + ".json")).read_text())
    check_finite(record)
    return record


def transition():
    import numpy as np
    data = read("competition")
    require([data[k] for k in ("b0", "rho", "inlet", "amplitude")] == [.04, .12, -.18, .03],
            "numerics", "transition parameters")
    # Independent quadrature in r = sqrt(b), without the endpoint singularity.
    c = math.sqrt(data["b0"])
    nodes, weights = np.polynomial.legendre.leggauss(48)
    r = c * (nodes + 1.) / 2.
    integrand = -1. - 2.*r**3 - r**4/(1. + 2.*r)
    multiplier = math.exp(c * np.dot(weights, r*integrand))
    require(abs(data["l1"] - multiplier) < 1.e-13,
            "numerics", "independent slow multiplier calculation")

    # Expand (1+z)/(1-z) for the explicit frozen orbit. Here |z| <= 1/19.
    # This re-evaluates the plotted integral without adaptive quadrature.
    ratio = (data["inlet"] + c) / (data["inlet"] - c)

    def value(rate):
        series = sum(ratio**j * rate / (rate + c*j) for j in range(1, 24))
        return -multiplier * c * (1. + 2.*series) / math.sqrt(2.)

    for i, (rate, plotted) in enumerate(data["curve"]):
        require(abs(value(rate)-plotted) < 1.e-12 and
                abs(math.log(rate/.001)-i*math.log(50000.)/160.) < 1.e-12,
                "numerics", "transition quadrature and logarithmic abscissa")
    for row in data["rows"]:
        require(abs(row["prediction"]-value(row["rate"])) < 1.e-12 and
                abs(row["scaled"]/row["prediction"]-row["ratio"]) < 1.e-12,
                "numerics", "independent evaluation at sampled rates")
    require(abs(data["eps_first"]+.13583920458)<1.e-10 and
            abs(data["rank_first"]+.12225528412)<1.e-10,
            "numerics", "two iterated limits")
    rates = [.002, .01, .05, .2, 1., 5., 25.]
    require([(r["N"], r["rate"]) for r in data["rows"]]
            == [(n, rate) for n in [128, 512, 2048] for rate in rates],
            "numerics", "positive-parameter variation sample")
    for row in data["rows"]:
        require(row["method_change"]<2.e-9 and row["speed"]>0 and
                abs(row["eps"]*row["N"]**2-row["rate"])<1.e-12,
                "numerics", "positive-parameter variational comparison")
        if row["N"]==2048:
            require(abs(row["ratio"]-1)<.0013, "numerics", "high frequency response")
    require(round(data["eps_first"], 7) == -.1358392
            and round(data["rank_first"], 7) == -.1222553
            and round(multiplier, 7) == .9605282, "numerics", "printed endpoints")
    curve = data["curve"]
    require(len(curve)==161 and all(b[0]>a[0] and b[1]>a[1]
            for a,b in zip(curve,curve[1:])) and
            data["eps_first"]<curve[0][1]<curve[-1][1]<data["rank_first"],
            "numerics", "plotted crossover and orientation")
    require([(r["N"], r["rate"]) for r in data["nonlinear"]] ==
            [(32, .01), (32, .2), (32, 1.), (64, .2)],
            "numerics", "nonlinear sample")
    require(max(r["refined_rank"] for r in data["nonlinear"]) == 132,
            "numerics", "highest nonlinear rank")
    for row in data["nonlinear"]:
        require(row["speed"]>0 and row["refined_rank"]==2*row["N"]+4 and
                abs(row["refined"]-row["mixed"])<1.e-10 and
                abs(row["scaled"]-row["refined"])<1.e-10,
                "numerics", "nonlinear high pair against mixed variation")


def fast_and_slow_pairs():
    data = read("fastpair")
    rows = data["rows"]
    require(abs(data["limit"]-.4097884619944) < 1.e-12, "numerics", "common pair coefficient")
    scales = [.04, 1., 25.]
    require([(r["N"], r["scale"]) for r in rows]
            == [(n, x) for n in [64, 128, 256] for x in scales],
            "numerics", "fast and slow pair grid")
    for row in rows:
        n, scale = row["N"], row["scale"]
        require(row["speed"] > 0 and row["change"] < 9.e-9 and
                abs(row["eps"]*n**4-scale) < 1.e-13, "numerics", "pair integration")
        require(abs(row["fast"]/row["slow"]*scale-row["raw_ratio"]) < 1.e-13 and
                abs(row["raw_ratio"]/scale-1) < 2./n, "numerics", "relative pair weights")
        for name, bound in [("fast", 1.04), ("slow", 3.05)]:
            ratio = row[name]/data["limit"]
            require(abs(ratio-row[name+"_ratio"]) < 1.e-12 and 0 < 1-ratio < bound/n,
                    "numerics", f"{name} pair response at the sampled scales")


def coupled():
    dynamic, coarse, refined = read("dynamic")
    f = dynamic["coefficients"]
    for run in [dynamic, coarse, refined]:
        c = run["coefficients"]
        require(c["residual"] < 1.e-14, "numerics", "fold and kernel")
        require(abs(c["Cv"][0]+c["CT"])<1.e-11 and c["Cu"][0] == 0.,
                "numerics", "fixed section constraints")
        require(abs(c["CT"]-f["CT"]) < 1.e-6, "numerics", "finite time change")
        for row in run["rows"]:
            require(row["mean_defect"] < 1.e-11 and row["speed"] > 0,
                    "numerics", "exit crossing")
            require(abs(row["time_regular"]-c["CT"]-row["err_T"]) < 1.e-12,
                    "numerics", "time normalization")
    require(abs(f["T"]-.0395333540322) < 1.e-11 and
            abs(f["D"]-2.335066047)<1.e-8 and
            abs(f["J"]+.81374821)<1.e-7 and abs(f["CT"]+5.5606111)<1.e-6,
            "numerics", "coupled coefficients")
    for primary in dynamic["rows"]:
        eta = primary["eta"]
        alt = next((r for r in refined["rows"] if r["eta"] == eta), None)
        if eta >= .0005 and alt:
            require(abs(primary["err_T"]-alt["err_T"]) < 1.e-7, "numerics",
                    "physical-time refinement")
            require(abs(primary["err_u"]-alt["err_u"]) < 1.e-4, "numerics",
                    "fast field refinement on displayed range")
    require([round(r["rows"][-1]["err_u"], 4) for r in [dynamic, refined]] ==
            [.0073, .0042], "numerics", "reported sensitivity at the smallest eta")
    last = next(z for z in dynamic["rows"] if z["eta"] == .0005)
    require(max(abs(last["err_T"]),last["err_v"],last["err_u"]) < .003,
            "numerics", "three-component subtraction")

    require([(r["N"], r["method"], r["rtol"]) for r in (dynamic, coarse, refined)]
            == [(12, "Radau", 3.e-12), (16, "BDF", 1.e-11), (16, "Radau", 1.8e-13)],
            "numerics", "physical integration settings")
    etas = [[.02, .01, .005, .002, .001, .0005, .00025, .000125],
            [.01, .002, .0005], [.01, .002, .001, .0005, .00025, .000125]]
    for run, expected in zip((dynamic, coarse, refined), etas, strict=True):
        require([r["eta"] for r in run["rows"]] == expected, "numerics", "passage sample")
        c = run["coefficients"]
        require(abs(c["J"]-c["incoming_log"]+c["c"]/c["kappa"]**2) < 1.e-13,
                "numerics", "logarithmic coefficient")
        require(abs(c["CT"]-c["C_A"]-c["C_o"]) < 1.e-13,
                "numerics", "finite coefficient")
        require(abs(c["D"]*(c["nu"]*c["kappa"])**(1./3.)-2.338107410459767) < 1.e-12,
                "numerics", "Airy zero")
        for row in run["rows"]:
            eta, time = row["eta"], row["time_after_contact"]
            require(abs(row["scaled"] - eta*time) < 1.e-12 and
                    abs(row["time_regular"] - (time-c["D"]/eta-
                        c["J"]*math.log(1./eta))) < 1.e-10,
                    "numerics", "delay and regular time")
    for name, digits, expected in [("T", 11, .03953335403), ("D", 8, 2.33506605),
                                   ("incoming_log", 8, .00017802), ("J", 8, -.81374821),
                                   ("CT", 7, -5.5606111)]:
        require(round(f[name], digits) == expected, "numerics", f"displayed {name}")


def sensitivity():
    data = read("sensitivity")
    group = "sensitivity"
    rows = data["rows"]
    require([data[k] for k in ("rank", "switch", "final_rtol", "final_atol")] ==
            [12, .04, 5.e-14, 5.e-18], group, "outgoing coordinates")
    etas = [.001, .0005, .000125]
    require([(r["grid"], r["eta"], r["rtol"]) for r in rows] ==
            [(k, e, tol) for k in [37, 48] for e in etas for tol in [3.e-12, 2.e-13]],
            group, "same-rank tests")
    direct = {r["eta"]: r for r in read("dynamic")[0]["rows"]}
    for row in rows:
        eta = row["eta"]
        require(row["rank"] == 12 and row["eps"] == eta**3
                and row["speed_at_switch"] > 0 and row["speed_at_exit"] > 0,
                group, "section orientation")
        require(row["direct_mean_defect"] < 1.e-11 and row["frozen_difference"] < 3.e-14
                and abs(row["matched_T"]-row["direct_T"]) < 2.e-9, group, "switch comparison")
        if row["grid"] == 37 and row["rtol"] == 3.e-12:
            for field in ["u", "v", "T"]:
                require(abs(row["direct_"+field]-direct[eta]["err_"+field]) < 1.e-11,
                        group, f"direct integration {field}")
        if eta == .0005:
            require(abs(row["unit_perturbation"]-8.e-5) < 1.e-18,
                    group, "size of a field perturbation after division")
    for eta, method, lo, hi, digits in [
        (.0005, "direct", .00256, .00262, 5),
        (.0005, "matched", .00252, .00253, 5),
        (.000125, "direct", .0073, .0159, 4),
        (.000125, "matched", .00068, .00088, 5),
    ]:
        values = [r[method+"_u"] for r in rows if r["eta"] == eta]
        require((round(min(values), digits), round(max(values), digits)) == (lo, hi),
                group, f"observed range {method} at {eta}")
    for row in rows:
        if row["eta"] == .001:
            require(abs(row["direct_u"]-.00498) < 6.e-6
                    and abs(row["matched_u"]-.00497) < 4.e-6, group, "values at eta=.001")


def memory():
    main, ref = read("memory")
    require(abs(main["multiplier"] - read("competition")["l1"]) < 1.e-13,
            "numerics", "two slow multiplier calculations")
    for result, n, tol, etas in [
        (main, 8, 6.e-11, [.04, .02, .01, .005, .002, .001, .0005]),
        (ref, 12, 4.e-12, [.02, .005, .001]),
    ]:
        require([result[k] for k in ("N", "b0", "rho", "means", "delta", "rtol")] ==
                [n, .04, .12, [-.22, -.18], .01, tol],
                "numerics", "fast entrance parameters")
        first, second = result["impulses"]
        predicted = result["multiplier"] * (second - first)
        require(abs(predicted - result["predicted"]) < 1.e-17 and
                round(predicted * 1.e7, 5) == 4.88347, "numerics", "frozen prediction")
        require([r["eta"] for r in result["rows"]] == etas,
                "numerics", "fast transient sample")
        for row in result["rows"]:
            u, v = row["values"]
            require(row["eps"] == row["eta"]**3 and
                    abs(v-u-row["difference"]) < 1.e-17 and
                    abs(row["ratio"] - (v-u)/predicted) < 1.e-12,
                    "numerics", "normalization by frozen prediction")
        sample = next(r for r in result["rows"] if r["eta"] == .001)
        require(round(sample["difference"] * 1.e7, 5) == 4.88345,
                "numerics", "fast transient repeat at .001")
    require(round(main["rows"][0]["difference"] * 1.e7, 5) == 4.84890 and
            abs(main["rows"][-1]["ratio"]-1) < 1.e-5,
            "numerics", "fast transient endpoints")
    for row in ref["rows"]:
        repeat = next(r for r in main["rows"] if r["eta"] == row["eta"])
        require(abs(repeat["difference"]-row["difference"]) < 1.e-16,
                "numerics", "fast transient rank comparison")


def reduced():
    pair = read("pair")
    require([pair[k] for k in ("b0", "sigma", "alpha", "h")] == [.04, .012, .06, 2],
            "numerics", "nonconstant background")
    require([r["N"] for r in pair["rows"]] == [8, 12, 16, 20, 24, 32, 48, 64],
            "numerics", "pair sample")
    require(abs(pair["predicted"]["response"]-pair["alternate"]["response"]) < 1.e-12,
            "numerics", "independent background response")
    ratios = []
    for r in pair["rows"]:
        n = r["N"]
        amp = pair["alpha"] / (1+n*n)
        omega = amp**2 / n**2
        ratios.append(r["ratio"])
        require(r["n"] == 2*n+6 and r["quadrature"] == 3 and
                max(r["max_fold_defect"], r["max_kernel_defect"]) < 1.e-13,
                "numerics", "reduced fold and direction")
        require(abs(r["error_T"]/omega-r["normalized"]) < 1.e-12 and
                abs(r["normalized"]/pair["predicted"]["response"]-r["ratio"]) < 1.e-12,
                "numerics", "normalized time displacement")
    require(all(x < y for x, y in zip(ratios, ratios[1:])) and
            (round(ratios[0], 5), round(ratios[-1], 5)) == (.89383, .98463),
            "numerics", "pair ratios")
    require(abs(pair["predicted"]["response"]+.01570979234)<1.e-9, "numerics", "impulse")
    require(max(z["alternate_change"] for z in pair["rows"]) < 1.e-12,
            "numerics", "pair quadrature and rank")
    require(.98 < pair["rows"][-1]["ratio"] < .99, "numerics", "last pair ratio")
    orders = read("orders")
    for row in orders["rows"]:
        require(row["alternate_change"] < 1.e-10*abs(row["moment"]),
                "numerics", "mixed response ODE integrator comparison")
        if row["N"] <= 64:
            require(row["quadrature_change"] < 1.e-10*abs(row["moment"]),
                    "numerics", "mixed response direct nested quadrature")
        if row["N"] == 1024:
            require(abs(row["ratio"]-1.) < .003, "numerics", "three elliptic orders")
    require([(r["d"], r["N"]) for r in orders["rows"]]
            == [(d, 2**j) for d in range(3) for j in range(3, 11)],
            "numerics", "three orders of elliptic smoothing")
    fine = [round(r["ratio"], 5) for r in orders["rows"] if r["N"] == 1024]
    coarse = [r["ratio"] for r in orders["rows"] if r["N"] == 16]
    require(fine == [.99902, .99805, .99708] and round(coarse[1], 3) == -60.415
            and coarse[2] > 9.e5, "numerics", "finite-cutoff ratios")


if __name__ == "__main__":
    matching()
    spatial()
    rates()
    coupled()
    sensitivity()
    memory()
    reduced()
    fast_and_slow_pairs()
    transition()
    print("Checks passed", dict(COUNT))
    (ROOT / "build").mkdir(exist_ok=True)
    (ROOT / "build" / "checks.json").write_text(json.dumps(COUNT, indent=2) + "\n")

