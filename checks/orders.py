"""Three possible rates of the mixed second variation at homogeneous data.

For f=u^2-v the entire mixed derivative in the first slow mode can be
obtained without integrating any higher derivatives in the fast equation.
Integrate a scalar Volterra integral in the slow time rescaled by N^2.
The cutoff is C-infinity, zero on (-inf,.02], one on [.03,inf).
"""
from pathlib import Path
from math import exp, sqrt
import json

from scipy.integrate import solve_ivp, quad

ROOT = Path(__file__).resolve().parents[1]
B0 = .04


def switch(b):
    # chi, chi', chi''. Write exp(-1/x)/(exp(-1/x)+exp(-1/(1-x)))
    # as a logistic function and use the small exponential on either side.
    x = (b-.02)*100.
    if x < 1.e-6:
        return 0., 0., 0.
    if x > 1.-1.e-6:
        return 1., 0., 0.
    y = 1./(1.-x) - 1./x
    e = exp(-abs(y))
    c = (1. if y >= 0 else e)/(1.+e)
    slope = 100.*((1.-x)**(-2)+x**(-2))
    curve = 2.e4*((1.-x)**(-3)-x**(-3))
    prod = e/(1.+e)**2
    return c, prod*slope, prod*(curve+(1.-2.*c)*slope**2)


def coefficients(b, d):
    if d == 0:  # g=v^2
        return 0., 2*b, 0., 2.
    if b <= .02:
        return 0., 0., 0., 0.
    c, cp, cpp = switch(b)
    if d == 1:  # g=u*v*chi(v)
        c, cp, cpp = b*c, c+b*cp, 2*cp+b*cpp
    # d == 2 uses g=u*chi(v)
    u = -sqrt(b)
    return c, u*cp, cp, u*cpp


def integrands(b, n, d):
    gu, gv, guv, gvv = coefficients(b, d)
    a = 2*sqrt(max(b, 0.))
    h1, hn, hp = -1./(1.+a), -1./(n*n+a), -1./((n+1)**2+a)
    reaction = gv + gu*(hn+hp-h1)
    mixed = gvv + guv*(hn+hp) - 2*gu*h1*hn*hp
    return reaction, mixed


def moment(n, d, tolerance, method="DOP853"):
    rate = float(n*n+(n+1)**2-1)
    scale = (n*n)**(d+1)/rate/sqrt(2.)

    def rhs(s, x):
        reaction, mixed = integrands(B0-s/rate, n, d)
        return reaction/rate, scale*mixed*exp(-s+x[0])

    # Avoid missing the rapid initial integral or the smooth switch.
    stops = sorted({0., min(55., B0*rate), .01*rate, .02*rate, B0*rate})
    y = (0., 0.)
    for left, right in zip(stops, stops[1:]):
        sol = solve_ivp(rhs, (left, right), y, method=method, rtol=tolerance,
                        atol=tolerance*1.e-3)
        if not sol.success:
            raise RuntimeError(sol.message)
        y = sol.y[:, -1]
    return float(y[1])


def direct(n, d):
    # Nested quadrature on the original slow time interval.
    def f(t):
        phase = quad(lambda s: integrands(B0-s, n, d)[0], 0., t,
                     points=[.01, .02], epsabs=5.e-13, epsrel=5.e-13)[0]
        mult = exp(-(n*n+(n+1)**2-1)*t+phase)
        return (n*n)**(d+1)*integrands(B0-t, n, d)[1]*mult/sqrt(2.)
    return quad(f, 0., B0, points=[.01, .02], epsabs=2.e-12, epsrel=2.e-12)[0]


def run():
    predictions = [1/sqrt(2.), -1/sqrt(2.), 1/(sqrt(2.)*(1+2*sqrt(B0)))]
    rows = []
    for d in range(3):
        for n in [8, 16, 32, 64, 128, 256, 512, 1024]:
            value = moment(n, d, 2.e-13)
            alternate = moment(n, d, 3.e-12, method="RK45")
            entry = dict(d=d, N=n, moment=value, ratio=value/predictions[d],
                         alternate_change=abs(value-alternate))
            if n in {8, 16, 32, 64}:
                entry["quadrature_change"] = abs(value-direct(n, d))
            rows.append(entry)
            print(d, n, entry, flush=True)
    return dict(b0=B0, predicted=predictions, rows=rows)


if __name__ == "__main__":
    (ROOT/"output"/"orders.json").write_text(json.dumps(run(), indent=2)+"\n")

