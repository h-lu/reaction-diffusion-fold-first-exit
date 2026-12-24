"""Draw the passage and proof figures from formulas or the stated finite-rank IVPs.

Run after figures.py. Without arguments this writes output/proof-figures.json
and six TikZ fragments. --check is read-only. --show NAME prints the exact
block for the self-contained article. No external artwork enters the paper.
"""
from pathlib import Path
import argparse
import json
import math
import re

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import airy, ai_zeros

from dynamic import Model
from figures import inline, point, polyline, require

ROOT = Path(__file__).resolve().parents[1]
FIG = ROOT / "figures"
SAVE = ROOT / "output" / "proof-figures.json"
NAMES = ("geometry", "lag", "inverse", "clocks", "projection", "sampling")


def curve(points, transform):
    return polyline([point(*transform(x, y)) for x, y in points])


def airy_data():
    """Universal leading profile. S denotes hat{s}=beta*s, Y denotes hat{x}=kappa*W/beta."""
    def Y(s):
        ai, aip = airy(-s)[:2]
        return float(aip/ai)

    pole = float(-ai_zeros(1)[0][0])
    def inverse(y):
        return brentq(lambda s: Y(s)-y, 0., pole-1.e-5, xtol=8.e-16, rtol=1.e-15)

    edge = inverse(3.5)
    turn = inverse(2.)
    # Parametrizing the root by its value avoids a chord across the cusp.
    ss = np.unique(np.r_[np.linspace(-4, 0, 49), np.linspace(0, edge, 75), turn])
    yy = np.unique(np.r_[np.linspace(1, 2, 46),np.linspace(2, 8, 101)])
    return dict(zeta=pole, marked=[turn, 2.],
                W=[[s, Y(s)] for s in ss],
                root=[[-v*v, -v] for v in np.linspace(2, 0, 51)],
                inverse=[[y, inverse(y)] for y in yy],
                asymptote=[[y, pole-1/y] for y in yy])


def clock_data(passage):
    """Use the very same entrance in both runs, including the fast projection.

    At rank 1 the mean of U_12(w) need not be the homogeneous equilibrium.
    The clock is t-T_12/epsilon in fast units. Invert only the increasing
    portion sampled in the panel. The full integrations start at the entrance.
    """
    eta, n = .02, 12
    m = Model(n)
    T = passage["T"]
    eps = eta**3
    u = m.equilibrium(passage["a0"],m.z0).u
    require(abs(m.fast(u)[0]-m.b0) < 2.e-15, "Rank-12 entrance")
    starts = [u[0], m.b0]
    paths = []
    functions = []
    for rank in (1, n):
        def rhs(t, state):
            b = m.b0 - T - eps*t
            if rank == 1:
                a = state[0]
                return np.array([(1+.8*a)*a*a-b])
            uu, v = state[:n], np.r_[b, state[n:]]
            return np.r_[m.fast(uu)-v, eps*m.slow(uu, v)[1:]]

        def event(t, state):
            return state[0]-m.rho

        event.direction, event.terminal = 1, True
        start = u[:1] if rank == 1 else np.r_[u,m.z0]
        sol = solve_ivp(rhs, (-T/eps, 5/eta), start, method="Radau",
                        rtol=3.e-12, atol=3.e-16, events=event, dense_output=True)
        require(sol.status == 1 and len(sol.t_events[0]) == 1 and
                np.max(sol.y[0,:-1]) < m.rho, "First upward event")
        hit = float(sol.t[-1])
        speed = float(rhs(hit, sol.y[:,-1])[0])
        require(abs(sol.y[0,-1]-m.rho) < 2.e-13 and speed > 0, "Transverse hit")
        first = int(np.flatnonzero(sol.y[0] >= -.02)[0])-1
        require(first >= 0 and np.all(np.diff(sol.y[0,first:])>0), "Increasing branch")
        traj = sol.sol
        begin = float(sol.t[first])

        def inverse(a):
            if a == m.rho:
                return 1000*eps*hit
            t = brentq(lambda time: traj(time)[0]-a, begin, hit, xtol=2.e-14)
            return 1000*eps*t

        # Refine by the deviation from a printed chord in the vertical
        # coordinate. Use a separate integration in proof_checks.py.
        samples = {}
        def value(a):
            if a not in samples:
                samples[a] = inverse(a)
            return samples[a]

        def segment(a,b):
            c = (a+b)/2
            gap_mm = abs(value(c)-(value(a)+value(b))/2)*34
            if gap_mm <= .004:
                return [a]
            return segment(a,c)+segment(c,b)

        aa = segment(-.02,.04)+segment(.04,.12)+[m.rho]
        onset = m.b0 if rank == 1 else T
        theta = T+eps*hit
        paths.append(dict(rank=rank, fold=onset, theta=theta, scaled_fold=1000*(onset-T),
                          scaled_event=1000*eps*hit, speed=speed, a04=value(.04),
                          delay=theta-onset, points=[[a,value(a)] for a in aa]))
        functions.append(traj)
    early = paths[1]["scaled_event"]
    same = float(functions[0](early/(1000*eps))[0])
    require(paths[0]["scaled_event"] > early and -.02 < same < m.rho, "Event order")
    a = paths[0]["points"]
    a.append([same,early])
    a.sort()
    return dict(eta=eta, epsilon=eps, L=math.pi, rho=m.rho, T12=T, initial_means=starts,
                u12=u.tolist(), w12=[m.b0,*m.z0], paths=paths, same_time=[same,early],
                fold_gap=paths[0]["fold"]-T, event_gap=paths[0]["theta"]-paths[1]["theta"],
                delay_gap=paths[0]["delay"]-paths[1]["delay"])


def sampling_data():
    # d(log t), not dt.  Locations of the maxima are included exactly.
    rates = [math.exp(4),1.,math.exp(-4)]
    result = []
    for rate in rates:
        peak = -math.log(2*rate)
        def weight(y):
            x = 2*rate*math.exp(y)
            return x*math.exp(-x)
        knots = sorted(set(np.linspace(-8,7,241).tolist()+[peak]))
        result.append(dict(rate=rate,peak=peak,values=[[r,weight(r)] for r in knots]))
    return result


def data():
    passage = json.loads((ROOT/"output"/"figures.json").read_bytes())["passage"]
    return {"geometry": {"type":"schematic", "projection":["mean u","mean v"]},
            "lag": {"slice":"schematic","factors":[[r,r**.5,1/r] for r in (100,10,1,.1)]},
            "inverse": airy_data(), "clocks":clock_data(passage),
            "projection":{"type":"schematic","midpoint_fraction":.5,
                          "shares":[[c, 1/(1+c),c/(1+c)] for c in np.geomspace(.01,100,101)]},
            "sampling":sampling_data()}


def geometry_fields(d):
    require(d["type"] == "schematic", "Geometry status")
    return {}


def lag_fields(d):
    def pos(r,f):
        return point(1.64*(2-math.log10(r)),1.14*(2+math.log10(f)))
    rows = d["factors"]
    return dict(rootLeft=pos(*rows[0][:2]), rootRight=pos(*rows[-1][:2]),
                lagLeft=pos(rows[0][0],rows[0][2]),lagRight=pos(rows[-1][0],rows[-1][2]),
                meet=pos(1,1))


def inverse_fields(d):
    def left(s,y):
        return (.76*(s+4),.69*(y+2.5))

    def right(y,s):
        return (.69*(y-1),3.05*(s-1.2))

    return dict(airy=curve(d["W"],left), root=curve(d["root"],left),
                inverse=curve(d["inverse"],right), tail=curve(d["asymptote"],right),
                leftMark=point(*left(*d["marked"])),rightMark=point(*right(*d["marked"][::-1])),
                poleX=f'{left(d["zeta"],0)[0]:.5f}',poleY=f'{right(1,d["zeta"])[1]:.5f}')


def clocks_fields(d):
    def pos(a,y):
        return (68*(a+.02),3.4*(y+.25))
    fields = {"same":point(*pos(*d["same_time"]))}
    for row in d["paths"]:
        name = "one" if row["rank"]==1 else "many"
        fields[name] = curve(row["points"],pos)
        fields[name+"End"] = point(*pos(d["rho"],row["scaled_event"]))
        fields[name+"Value"] = f'{row["scaled_event"]:.3f}'
        fields[name+"Pair"] = point(*pos(.04,row["a04"]))
    fields["foldY"] = f'{pos(0,d["paths"][0]["scaled_fold"])[1]:.5f}'
    fields["foldValue"] = f'{d["paths"][0]["scaled_fold"]:.3f}'
    return fields


def projection_fields(d):
    require(d["midpoint_fraction"] == .5, "Midpoint")
    def axes(c,fraction):
        return 2.36*(math.log10(c)+2), 2.43*fraction
    return {name:curve([(row[0], row[i]) for row in d["shares"]],axes)
            for i,name in enumerate(("slowShare","fastShare"),1)}


def sampling_fields(d):
    def pos(y,weight):
        return (.69*(y+8),6.8*weight)
    out = {}
    for name,series in zip(("early","middle","late"), d, strict=True):
        out[name] = curve(series["values"],pos)
        out[name+"Peak"] = point(*pos(series["peak"], 1/math.e))
    return out


def render(name, values):
    fun = dict(geometry=geometry_fields, lag=lag_fields, inverse=inverse_fields,
               clocks=clocks_fields, projection=projection_fields, sampling=sampling_fields)
    template = (FIG / f"{name}.tikz.in").read_text()
    tags = fun[name](values)
    pattern = r"@(\w+)@"
    require(set(re.findall(pattern,template)) == tags.keys(), "Fields in "+name)
    return re.sub(pattern,lambda match: tags[match[1]],template)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--show",choices=NAMES)
    opt = parser.parse_args()
    if opt.check or opt.show:
        entries = json.loads(SAVE.read_bytes())
    else:
        entries = data()
        SAVE.write_text(json.dumps(entries,indent=2,allow_nan=False)+"\n")
    if opt.show:
        print(inline(opt.show,render(opt.show,entries[opt.show])))
        return
    source = (ROOT/"first-exit.tex").read_text()
    for name in NAMES:
        result = render(name,entries[name])
        file = FIG / (name+".tikz")
        if opt.check:
            require(file.read_text()==result and source.count(inline(name,result))==1,
                    "Mismatch in "+name)
            print("Matched template, record, TikZ and article for",name)
        else:
            file.write_text(result)
            print("Wrote",file.relative_to(ROOT))


if __name__ == "__main__":
    main()
