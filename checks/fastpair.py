"""Compare fast and slow pair errors when the slow reaction is χ(v)u.

At the constant entrance the two mixed derivatives have the same
predicted coefficient after different scalings. Integrate both for
the actual equation, with epsilon*N^4 prescribed.
"""
from pathlib import Path
import json
import math

import numpy as np
from scipy.integrate import quad

from competition import event_solve, B0
from orders import switch, coefficients

ROOT = Path(__file__).resolve().parents[1]


def predict():
    def growth(b):
        gu, gv, _, _ = coefficients(b, 2)
        return -1+gv-gu/(1+2*math.sqrt(b))

    exponent = quad(growth, 0., B0, points=[.02, .03], epsabs=1.e-13, epsrel=1.e-13)[0]
    return math.exp(exponent)/(math.sqrt(2)*(1+2*math.sqrt(B0)))


def run(n, scale, method, tolerance):
    mu, nu = n*n, (n+1)**2
    eps = scale/mu**2

    def rhs(b, data):
        # For the fast pair x=exp(j^2 theta) U_j, z=exp(j^2 theta) j^2 V_j/eps.
        # For the slow pair X=exp(j^2 theta) j^2 U_j, Z=exp(j^2 theta) V_j.
        a, x, z, y, w, r, s, X, Z, Y, W, R, S = data
        g, gv, gvv = switch(b)
        H = math.exp(-(mu+nu)*max(0., B0-b))
        f1 = -(1-eps)*mu+2*a
        f2 = -(1-eps)*nu+2*a
        d = a*gv
        low = 2*a-1
        # The cross source at frequency 1 is the product of two
        # differently normalized high modes times 1/sqrt(2).
        fast_source = (gv*(x*w*eps/nu+y*z*eps/mu)+a*gvv*z*w*eps**2/(mu*nu))
        slow_source = gv*(X*W/mu+Y*Z/nu)+a*gvv*Z*W
        return np.array([
            a*a-b,
            f1*x-eps*z/mu, mu*g*x+eps*d*z,
            f2*y-eps*w/nu, nu*g*y+eps*d*w,
            low*r-eps*s+math.sqrt(2)*mu*H*x*y,
            eps*(d-1)*s+g*r+H*mu*fast_source/math.sqrt(2),
            f1*X-mu*Z, eps*(g*X/mu+d*Z),
            f2*Y-nu*W, eps*(g*Y/nu+d*W),
            low*R-S+math.sqrt(2)*mu**2*H*X*Y/nu,
            eps*((d-1)*S+g*R+H*mu**3*slow_source/math.sqrt(2))])

    start = [-math.sqrt(B0), 1., 0., 1., 0., 0., 0., 0., 1., 0., 1., 0., 0.]
    end, speed = event_solve(eps, start, rhs, None, tolerance, tolerance*1.e-4, method)
    return float(end[6]), float(end[12]), speed


def main():
    coefficient = predict()
    rows = []
    for n in [64, 128, 256]:
        for scale in [.04, 1., 25.]:
            fast, slow, speed = run(n, scale, "Radau", 4.e-9)
            other_f, other_s, _ = run(n, scale, "BDF", 5.e-10)
            change = max(abs(fast-other_f), abs(slow-other_s))
            print(n, scale, fast, slow, coefficient, fast/slow*scale, change, flush=True)
            rows.append(dict(N=n, eps=scale/n**4, scale=scale, speed=speed, fast=fast, slow=slow,
                             fast_ratio=fast/coefficient, slow_ratio=slow/coefficient,
                             raw_ratio=fast/slow*scale, change=change))
    out = dict(b0=B0, limit=coefficient, rows=rows)
    (ROOT/"output"/"fastpair.json").write_text(
        json.dumps(out, indent=2, allow_nan=False)+"\n")


if __name__ == "__main__":
    main()
