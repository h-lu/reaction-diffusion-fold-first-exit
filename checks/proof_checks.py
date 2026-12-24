"""Independently check the new pictures and the mixed-response plot.

Use the paper's formulas, the independent equilibrium solver and cosine
convolutions in figure_checks.py. We do not import the drawing routines or
the solvers used to generate data. Distances to chords are sampled on the
printed scales. They are diagnostics, without any interpolation or PDE
enclosure claim.
"""
import json
import math
import re

import mpmath as mp
import numpy as np
from scipy.integrate import quad, solve_ivp

from figure_checks import (ROOT, FIG, read, require, reduced_check,
                           projected_products, plotted_coordinates)


def gap(x, y, tol, message):
    a, b = np.asarray(x, float), np.asarray(y, float)
    require(a.shape == b.shape, message + " (shape)")
    err = float(np.max(np.abs(a-b)))
    require(err <= tol, f"{message} difference {err:.4g} > {tol:.4g}")
    return err


def drawing(stem):
    src = (ROOT / "first-exit.tex").read_text()
    start, end = f"% BEGIN {stem}\n", f"% END {stem}"
    require(src.count(start) == src.count(end) == 1, "Drawing keys")
    block = src.split(start)[1].split(end)[0]
    if stem != "transition":
        require((FIG / f"{stem}.tikz").read_text() == block, "Embedded "+stem)
    return block


def coord(x, y):
    return f"({x:.5f},{y:.5f})"


def plot_gap(p, x, y, message):
    return gap(p, np.column_stack((x, y)), 5.01e-6, message+" in cm")


def check_geometry(d):
    art = drawing("geometry")
    require(d["type"] == "schematic" and d["projection"] == ["mean u", "mean v"],
            "Projection and status of passage sketch")
    pattern = r"\\coordinate \(([FRE])\) at \(([\d.]+),([\d.]+)\);"
    pts = {key: (float(x), float(y)) for key, x, y in re.findall(pattern, art)}
    (af, bf), (ar, br), (ae, be) = (pts[key] for key in "FRE")
    require(af < ar == ae and bf == br > be, "Fold and section")
    require(f"({ar},0)" in art and "(F) -- " in art and " -- (R);" in art
            and r"$b_0-\theta_{e,N}$" in art and "$b_0-T_N$" in art,
            "Mean labels or frozen segment")
    curves = re.findall(r"\\draw\[pathA[^\]]*\] (.*?);", art)
    require(len(curves) == 3 and curves[-1].endswith("(E)"), "Actual path")
    points = [tuple(map(float, xy)) for line in curves for xy in
              re.findall(r"\(([\d.]+),([\d.]+)\)", line)] + [pts["E"]]
    require(points[0][1] == 5.22 and max(x for x, _ in points[:-1]) < ar
            and all(x <= xx and y >= yy for (x,y), (xx,yy) in zip(points, points[1:])),
            "Bezier controls before the section")
    return dict(type="schematic", checks=["first hit", "frozen ordinate", "delay sign"])


def check_lag(d):
    art = drawing("lag")
    # Test alignment in the schematic slice in centimetres.
    a0, b0, b = 2.60, .56, 2.08
    dx = 1.56*math.sqrt((b-b0)/2.6836)
    require("parabola bend (2.60,.56)" in art and "(1.426,2.08)" in art
            and "(3.774,2.08)" in art and "(.46,2.08)" in art
            and "(1.34,2.08) -- (.55,2.08)" in art, "Root positions and lag arrow")
    alignment = gap([1.426,3.774], [a0-dx, a0+dx], .001, "Schematic roots")
    # Recover both curves from dimensional factors before taking logarithms.
    for eta in (.02, .001):
        for i, (ratio, root_scale, lag_scale) in enumerate(d["factors"]):
            r, eps = ratio*eta**2, eta**3
            gap([ratio, root_scale, lag_scale], [10**(2-i), math.sqrt(r)/eta, eps/(r*eta)],
                5e-15, "Incoming scales")
            if i in (0,2,3):
                for y in (root_scale,lag_scale):
                    require(coord(i*1.64, 1.14*math.log10(100*y)) in art,
                            "Endpoints and intersection in lag plot")
    require("0/100,1.64/10,3.28/1,4.92/{0.1}" in art, "Decreasing r axis")
    return dict(root_alignment_cm=alignment, ratio_at_equality=1, eta_tested=[.02, .001])


def check_inverse(d):
    art = drawing("inverse")
    left_root, profile, tail, right = plotted_coordinates("inverse")
    s, y = np.asarray(d["W"]).T
    u, z = np.asarray(d["inverse"]).T
    r, g = np.asarray(d["root"]).T
    v, h = np.asarray(d["asymptote"]).T
    with mp.workdps(40):
        pole = float(-mp.airyaizero(1))

        def logder(time):
            t = -mp.mpf(float(time))
            return float(mp.airyai(t, 1)/mp.airyai(t))

        gap(pole, d["zeta"], 1e-14, "First zero")
        direct = gap([logder(t) for t in s], y, 1e-13, "Airy logarithmic derivative")
        inverse = gap([logder(t) for t in z], u, 2e-13, "Inverse by substitution")
        require(np.all(np.diff(s)>0) and np.all(np.diff(y)>0) and s[-1]<pole
                and np.all(np.diff(z)>0) and z[-1]<pole and z[0]>0,
                "Monotone Airy branch before its pole")
        m = d["marked"]
        gap([logder(m[0]),m[1]], [2,2], 1e-14, "Same point in both panels")
        for x, val in ((.76*(4+m[0]),.69*(2.5+m[1])), (.69*(m[1]-1),3.05*(m[0]-1.2))):
            require(coord(x,val)+" circle" in art, "Open marker")
        require(f"({.76*(4+pole):.5f},0)" in art and f"(0,{3.05*(pole-1.2):.5f})" in art,
                "Pole guides")
        # Midpoints of the direct and inverse graphs. On the inverse curve
        # compare the graph parametrized by time with the chord in the plane.
        samples = []
        for t, a, scale_x, scale_y in [(s,y,.76,.69),(z,u,3.05,.69)]:
            dx = scale_x*np.diff(t)
            dy = scale_y*np.diff(a)
            actual = np.array([logder(x) for x in (t[1:]+t[:-1])/2])
            offset = scale_y*(actual-(a[1:]+a[:-1])/2)
            samples.append(float(np.max(10*abs(offset*dx)/np.hypot(dx,dy))))
    gap(g, -np.sqrt(-r), 2e-15, "Negative root")
    gap(h, pole-1/v, 2e-14, "Inverse expansion")
    errors = [plot_gap(p, .76*(x+4), .69*(val+2.5), "Forward plot")
              for p,x,val in ((left_root,r,g),(profile,s,y))]
    errors += [plot_gap(p, .69*(x-1), 3.05*(val-1.2), "Inverse plot")
               for p,x,val in ((tail,v,h),(right,u,z))]
    require(art.index(".55/R_0") < art.index("5.43/M") < art.index("10.58/{p_\\rho/\\eta}"),
            "Matching intervals")
    require(max(samples)<.03, "Airy curve sampling")
    return dict(zeta=pole, marked_time=m[0], direct_error=direct, inverse_residual=inverse,
                midpoint_distances_mm=samples, max_plot_roundoff_cm=max(errors),
                data_nodes=len(s)+len(r)+len(u)+len(v))


def check_clocks(d):
    art = drawing("clocks")
    passage = read("figures")["passage"]
    u0, w, T, _ = reduced_check(passage)
    eta = .02
    eps = eta**3
    require([d["eta"],d["epsilon"],d["rho"],d["L"]] == [eta,eps,.12,math.pi],
            "Clock parameters")
    gap(d["T12"],T, 1e-13,"Time origin")
    gap(d["u12"],u0,2e-13,"Common fast entrance")
    gap(d["w12"],w,1e-15,"Common slow entrance")
    gap(d["initial_means"], [u0[0],w[0]], 1e-13, "Projected means")
    require(abs(u0[0]**2+.8*u0[0]**3-w[0])>1.e-6, "Distinct first-rank fast entrance")
    reports, sols, hits = [], [], []
    for n, row, plot in zip((1,12),d["paths"],plotted_coordinates("clocks"),strict=True):
        mu = np.arange(n)**2
        require(row["rank"]==n, "Rank ordering")

        def velocity(tau,state):
            u = state[:n]
            v = np.r_[w[0]-T-eta**2*tau,state[n:]]
            fast, slow = projected_products(u,v)
            return np.r_[(fast-v-mu*u)/eta,eta**2*(slow-mu*v)[1:]]

        def section(tau,state):
            return state[0]-.12

        section.direction, section.terminal = 1, True
        sol = solve_ivp(velocity,(-T/eta**2,5), np.r_[u0[:n],w[1:n]], method="BDF",
                        events=section,rtol=8e-13,atol=1e-16,dense_output=True)
        require(sol.status==1 and len(sol.t_events[0])==1 and max(sol.y[0,:-1])<.12,
                "Upward section event")
        end = sol.t[-1]
        speed = float(eta*velocity(end,sol.y[:,-1])[0])
        hit = float(T+eta**2*end)
        fold = .04 if n==1 else float(T)
        require(speed>0 and abs(sol.y[0,-1]-.12)<2e-12, "End of the integration")
        gap(row["fold"],fold,1e-13,"Reduced event")
        gap(row["speed"],speed,1e-9,"Fast speed")
        gap([row["theta"],row["delay"]],[hit,hit-fold],2e-11,"First passage")
        gap([row["scaled_event"],row["scaled_fold"]], [1000*(hit-T),1000*(fold-T)],
            2e-8, "Clock labels")
        for value in (hit,fold):
            if value!=T:
                require(f"{1000*(value-T):.3f}" in art, "Rounded clock ordinate")
        a,y = np.asarray(row["points"]).T
        require(np.all(np.diff(a)>0) and np.all(np.diff(y)>0)
                and a[0]==-.02 and a[-1]==.12, "Inverse sample range")
        gap(y[a==.04],[row["a04"]],1e-13,"Equal means")
        tau = np.minimum(y/(1000*eta**2),end)
        err = gap(sol.sol(tau)[0],a,1.e-8,"Reversed inverse samples")
        # Sample the graph in the order opposite to the production inversion.
        tt = np.linspace(tau[:-1],tau[1:],23,axis=1).ravel()
        aa = sol.sol(tt)[0]
        require(np.min(np.diff(aa))>=-1e-14, "Increasing at samples")
        chord = float(np.max(abs(np.interp(aa,a,y)-1000*eta**2*tt))*34)
        require(chord<.0042,"Inverse time interpolation")
        art_err = plot_gap(plot,68*a+1.36,.85+3.4*y,"Clock coordinates")
        for x,y0 in [(.12, row["scaled_event"]),(.04,row["a04"])]:
            require(" at "+coord(68*x+1.36,.85+3.4*y0)+";" in art, "Endpoint or connector")
        reports.append(dict(rank=n,first_hit=hit,fast_speed=speed,fold=fold,nodes=len(a),
                            max_sampled_chord_gap_mm=chord, max_mean_change=err,
                            max_plot_roundoff_cm=art_err, event_change=abs(row["theta"]-hit)))
        sols.append(sol.sol)
        hits.append(hit)
    early = hits[1]
    other = float(sols[0]((early-T)/eta**2)[0])
    require(hits[0]>early and -.02<other<0, "Earlier event")
    gap(d["same_time"],[other,1000*(early-T)],2e-8,"Common time")
    require(coord(68*d["same_time"][0]+1.36,.85+3.4*d["same_time"][1]) in art,
            "Common time marker")
    delta, shift = hits[0]-early, .04-float(T)
    gap([d["event_gap"],d["fold_gap"],d["delay_gap"]],
        [delta,shift,delta-shift],3e-11,"Split of difference")
    common = next(p for p in passage["trajectories"] if p["eta"]==eta)
    gap(common["event_x"],d["paths"][1]["scaled_event"],2e-9,
        "Same rank-12 event in Figures 2 and 6")
    src = (ROOT/"first-exit.tex").read_text()
    for v in (f"{other:.5f}", f"{shift:.8f}", f"{delta:.8f}"):
        require(v in src, "Printed first-hit comparison "+v)
    return dict(method="BDF, Fourier convolution, inner time", paths=reports,
                slow_time_gap=delta,contact_gap=shift,delay_gap=delta-shift,
                a1_at_earlier_hit=other)


def check_projection(d):
    art = drawing("projection")
    for token in [r"P_N U(w),P_N w", r"\widehat\theta", r"|\theta_1-\theta_0|",
                  r"(U(w),w)+(p,z)", r"r_{N,d}/R_{N,\varepsilon}"]:
        require(token in art, "Two-input configuration")
    require(d["type"]=="schematic" and d["midpoint_fraction"]==.5, "Diagram key")
    c, a, b = np.asarray(d["shares"]).T
    gap(c, np.logspace(-2,2,101),2e-13,"Ratio grid")
    gap(a+b,np.ones_like(c),3e-16,"Sum of shares")
    gap([a[50],b[50]],[.5,.5],1e-15,"Point of equality")
    # Evaluate the dimensional powers themselves for more than one h and d.
    errors = []
    q = float(1+256**2)
    for degree in (1,2):
        eps = c/q**degree
        for h in (1,5):
            slow, fast = q**(-h-degree-1),eps*q**(-h-1)
            errors.append(gap([slow/(slow+fast),fast/(slow+fast)],[a,b],4e-16,
                              "Fractions of the sharp scale"))
    left, right = plotted_coordinates("projection")
    xs = np.linspace(0,9.44,101)
    art_err = max(plot_gap(left,xs,2.43*a,"Slow share"),
                  plot_gap(right,xs,2.43*b,"Fast share"))
    return dict(ratios=len(c),powers_error=max(errors),max_plot_roundoff_cm=art_err)


def check_sampling(series):
    art = drawing("sampling")
    require(r"P_{N_k}w=w_{k-1}" in art and "N_k,N_k+1" in art
            and "Tail $w-w_k$" in art and r"4.55,.88" in art, "Retained region and first pair")
    require(.58<2.78<3.08<4.55<5.16<5.46<8.47 and
            all(mark in art for mark in [".28,.58,2.78,3.08","5.16,5.46","8.47,8.77"]),
            "Order of pair positions")
    out = []
    for p, row, exponent in zip(plotted_coordinates("sampling"),series,[4,0,-4],strict=True):
        r, values = np.asarray(row["values"]).T
        require(r[0]==-8 and r[-1]==7 and np.all(np.diff(r)>0), "Log window")
        rate = math.exp(exponent)
        gap(row["rate"],rate,2e-14,"Sampling rate")
        # Density from -d[exp(-2 lambda exp(r))]/dr and its exact window mass.
        def density(y):
            z = y+exponent+math.log(2)
            return np.exp(z-np.exp(z))

        err = gap(values,density(r),2e-15,"Density")
        peak = -exponent-math.log(2)
        gap([row["peak"],r[values.argmax()],max(values)], [peak,peak,1/math.e],
            1.e-14,"Maximum of density")
        require(coord(.69*(8+peak),6.8/math.e) in art, "Label at peak")
        window = quad(density,-8,7,epsabs=2e-14,epsrel=2e-14)[0]
        exact = math.exp(-2*rate*math.exp(-8))-math.exp(-2*rate*math.exp(7))
        gap(window,exact,2e-14,"Weight in displayed window")
        mass = quad(density,-48,12,points=[peak],epsabs=2e-14,epsrel=2e-14)[0]
        gap(mass,1.,2.e-14,"Mass including unplotted tails to working precision")
        art_err = plot_gap(p,.69*(r+8),6.8*values,"Weight curve")
        out.append(dict(rate=rate,window_mass=window,extended_mass=mass,peak=peak,
                        density_error=err,max_plot_roundoff_cm=art_err,nodes=len(r)))
    return out


def mixed_value(n, rate):
    """Solve (C.4) in unscaled coefficients, with x=N^2 theta then tau.

    In the second part tau=(theta-b0)/eta^2 avoids subtracting a large
    elapsed time near the section. The switch is at theta=0.015.
    """
    mu = n*n
    eps = rate/mu
    eta = eps**(1/3)
    modes = np.array([mu,(n+1)**2,1.])
    atol = 3e-15*np.array([1.,1/mu,1.,1/mu,1.,1/mu,1/mu])

    def derivative(b,state):
        a = state[0]
        u, v = state[1::2], state[2::2]
        du = (2*a-modes)*u-v
        dv = b*b*u+(2*a*b-modes)*v
        du[2] += math.sqrt(2)*u[0]*u[1]
        dv[2] += math.sqrt(2)*(b*(u[0]*v[1]+u[1]*v[0])+a*v[0]*v[1])
        ans = np.empty_like(state)
        ans[0] = a*a-b
        ans[1::2] = du
        ans[2::2] = eps*dv
        return ans

    def hit(t,state):
        return state[0]-.12

    hit.direction, hit.terminal = 1, True
    init = [-.18,0.,1.,0.,1.,0.,0.]
    early = solve_ivp(lambda x,y: derivative(.04-x/mu,y)/rate,(0.,.015*mu),
                      init,method="BDF",rtol=4e-11,atol=atol,events=hit)
    require(early.status==0 and max(early.y[0])<.12,"Entrance before the section")
    final = solve_ivp(lambda t,y: derivative(-eta**2*t,y)/eta,(-.025/eta**2,6.),
                      early.y[:,-1],method="BDF",rtol=4e-11,atol=atol,events=hit)
    require(final.status==1 and max(final.y[0,:-1])<.12 and abs(final.y[0,-1]-.12)<3e-11
            and .12**2+eta**2*final.t[-1]>0,"Mixed exit event")
    return float(mu*final.y[-1,-1])


def check_transition():
    d = read("competition")
    art = drawing("transition")
    require([d["b0"],d["rho"],d["inlet"]]==[.04,.12,-.18], "Mixed background")
    # Substitute b=z^2 and expand the ratio of the two frozen branches as
    # a geometric series with initial ratio -1/19. Twenty-four terms suffice.
    log_l = quad(lambda z: -2*z-4*z**4-2*z**5/(1+2*z), 0., .2)[0]
    factor = math.exp(log_l)/math.sqrt(2)

    def response(rate):
        series = math.fsum((-1/19)**k*rate/(rate+.2*k) for k in range(1,25))
        return -.2*factor*(1+2*series)

    endpoints = [-.2*factor,-.18*factor]
    gap(endpoints,[d["eps_first"],d["rank_first"]],1.e-14,"Endpoint limits")
    for level in endpoints:
        require(f"(0,{240*(level+.139):.5f})" in art,"Dashed endpoint level")
    rates, ref = np.asarray(d["curve"]).T
    gap(rates,np.exp(np.linspace(math.log(.001),math.log(50),161)),3e-13,"Reference grid")
    expected = [response(r) for r in rates]
    err = gap(ref,expected,1e-13,"Frozen profile integral")
    coords = re.findall(r"\((-?[\d.]+),(-?[\d.]+)\)",
                        art.split("plot coordinates {")[1].split("};")[0])
    art_err = [plot_gap(coords,2*np.log10(1000*rates),240*(ref+.139),"Reference")]
    series = re.findall(r"\\foreach \\xx/\\yy in \{(.*?)\}",art,re.S)
    result = []
    for n, block in zip((128,2048),series,strict=True):
        markers = re.findall(r"([\d.]+)/([\d.]+)",block)
        rows = [r for r in d["rows"] if r["N"]==n]
        rates = np.asarray([r["rate"] for r in rows])
        gap(rates,[.002,.01,.05,.2,1.,5.,25.],1.e-15,"Marker rates")
        vals = np.asarray([r["scaled"] for r in rows])
        calc = [mixed_value(n,r) for r in rates]
        change = gap(calc,vals,4e-9,"Mixed symbols at N="+str(n))
        art_err.append(plot_gap(markers,2*np.log10(1000*rates),240*(vals+.139),"Symbols"))
        result.append(dict(N=n,points=len(vals),mixed_change=change,values=calc))
    return dict(l1=math.exp(log_l),endpoints=endpoints,reference_nodes=len(ref),
                reference_error=err,markers=result,max_plot_roundoff_cm=max(art_err))


def main():
    d = read("proof-figures")
    report = dict(geometry=check_geometry(d["geometry"]),lag=check_lag(d["lag"]),
                  inverse=check_inverse(d["inverse"]),clocks=check_clocks(d["clocks"]),
                  projection=check_projection(d["projection"]),
                  sampling=check_sampling(d["sampling"]),transition=check_transition())
    data = json.dumps(report,indent=2,allow_nan=False)
    (ROOT / "build").mkdir(exist_ok=True)
    (ROOT / "build" / "proof-checks.json").write_text(data+"\n")
    print(data)


if __name__ == "__main__":
    main()
