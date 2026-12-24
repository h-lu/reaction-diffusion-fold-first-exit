"""Two high Neumann modes in mean-subtracted v^2 feedback.

Differences of nearby fold times are obtained by integrating the derivative
of the actual finite-rank event along the straight input segment. This
avoids subtracting close floating-point times. There is no linearization
in the amplitude in this identity.
"""
from pathlib import Path
import json
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

from dynamic import Model

ROOT = Path(__file__).resolve().parents[1]
B0, SIGMA, ALPHA = .04, .012, .06


def terminal(n, perturb, direction, rtol):
    m = Model(n, cubic=0., gain=0., intercept=1., z1=SIGMA, z2=0.)
    j = n-1
    V = m.V[:, 1:]
    P = m.P[1:]
    mu = m.mu[1:]
    # z is the slow fluctuation, w is its variation.
    def rhs(t, x):
        z, w = x[:j], x[j:]
        y = V @ z
        diagonal = (-mu+2*(B0-t))
        return np.concatenate((diagonal*z + P @ (y*y),
                               diagonal*w + P @ (2*y*(V @ w))))

    sol = solve_ivp(rhs, (0., B0+.002), np.r_[m.z0+perturb, direction],
                    method="DOP853", rtol=rtol, atol=rtol*1.e-4,
                    dense_output=True)
    if not sol.success:
        raise RuntimeError(sol.message)

    def fold_at(t):
        z = sol.sol(t)[:j]
        # Fixed point for a=-<w,w_a>, using a fresh elliptic solve.
        a = 0.
        for _ in range(12):
            state = m.equilibrium(a, z)
            a -= state.ba/2
            if abs(state.ba) < 4.e-16:
                return state
        raise RuntimeError("Fold solve failed")

    time = brentq(lambda t: B0-t-fold_at(t).v[0],
                  B0-.002, B0+.002, xtol=1.e-16, rtol=1.e-15)
    fold = fold_at(time)
    speed = fold.speed
    if speed < .9:
        raise RuntimeError("Poor transversality")
    return dict(T=time, response=(fold.phi[1:] @ sol.sol(time)[j:])/speed,
                fold_residual=abs(B0-time-fold.v[0]),
                kernel_defect=max(abs(fold.L @ fold.phi)))


def compute(N, n, points, tol):
    a = ALPHA/(1+N*N)
    direction = np.zeros(n-1)
    direction[N-1:N+1] = 1.
    if direction.sum()!=2:
        raise ValueError("Reference rank must include the pair")
    nodes, weights = leggauss(points)
    values = []
    for t in (1+nodes)/2:
        values.append(terminal(n, t*a*direction, direction, tol))
    integrated = .5*(N*N/a) * np.dot(weights, [v["response"] for v in values])
    return dict(N=N, n=n, quadrature=points, normalized=integrated,
                error_T=integrated*a*a/(N*N),
                max_fold_defect=max(v["fold_residual"] for v in values),
                max_kernel_defect=max(v["kernel_defect"] for v in values))


def run():
    low = np.zeros(23)
    low[0] = 1/np.sqrt(2)
    ref = terminal(24, 0., low, 2.e-13)
    check = terminal(16, 0., low[:15], 4.e-12)
    rows = []
    print("Predicted pair limit", ref, flush=True)
    for N in [8, 12, 16, 20, 24, 32, 48, 64]:
        data = compute(N, 2*N+6, 3, 3.e-12)
        alt = compute(N, 2*N+15, 4, 4.e-13)
        data["alternate_change"] = abs(data["normalized"]-alt["normalized"])
        data["ratio"] = data["normalized"]/ref["response"]
        rows.append(data)
        print(N, data["normalized"], data["ratio"], data["alternate_change"], flush=True)
    return dict(b0=B0, sigma=SIGMA, alpha=ALPHA, h=2,
                predicted=ref, alternate=check, rows=rows)


if __name__ == "__main__":
    payload = run()
    (ROOT/"output"/"pair.json").write_text(json.dumps(payload, indent=2)+"\n")
