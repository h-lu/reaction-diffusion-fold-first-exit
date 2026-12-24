"""Conditioning of the fast exit residual in Table 1.

Retain the same 12-dimensional cosine subspace for each field. Compare
the direct Radau section with another computation that switches to the
fast mean on the last piece of BOTH the actual and the frozen orbit.
Only the numerical evaluation changes. All errors are diagnostics.
"""
from copy import copy
import json
import numpy as np
from scipy.integrate import solve_ivp
from dynamic import ROOT, Model, coefficients, outgoing, physical_section, physical

RANK = 12
SECTION = 0.04
FINAL_RTOL = 5.e-14
RADAU_RTOLS = [3.e-12, 2.e-13]
ETAS = [0.001, 0.0005, 0.000125]


def finish(model, fold, start_u, *, eps=0., start_v=None, start_t=0.):
    """Advance to rho with a=<u> as independent variable.

    Store fast time relative to the reduced contact. For the actual solution
    the mean of v is prescribed by the clock. At eps=0, v is fixed at the
    fold and elapsed fast time has no effect on either field.
    """
    if start_v is None:
        start_v = fold.v
    if abs(start_u[0] - SECTION) > 1.e-11:
        raise RuntimeError("Incorrect starting section for change of variable")

    def unpack(a, state):
        t = state[0]
        u = np.r_[a, state[1:model.n]]
        v = np.r_[fold.v[0]-eps*t, state[model.n:]]
        return t, u, v

    def rhs(a, state):
        _, u, v = unpack(a, state)
        du = model.fast(u)-v
        if du[0] <= 0.:
            raise ArithmeticError("Loss of monotonicity along the outgoing piece")
        return np.r_[1., du[1:], eps*model.slow(u, v)[1:]]/du[0]

    start = np.r_[start_t, start_u[1:], start_v[1:]]
    # Radau locates the earlier section, DOP853 now ends at a fixed coordinate.
    sol = solve_ivp(rhs, (SECTION, model.rho), start, method="DOP853",
                    rtol=FINAL_RTOL, atol=FINAL_RTOL*1.e-4)
    if not sol.success:
        raise RuntimeError(sol.message)
    return unpack(model.rho, sol.y[:, -1])


def evaluate(grid):
    model = Model(RANK, grid=grid)
    co = coefficients(model)
    fold, jets = co.f, co.j
    mid = copy(model)
    mid.rho = SECTION
    frozen_mid = outgoing(mid, fold, jets)
    _, frozen_end, _ = finish(model, fold, frozen_mid.u)
    weight = np.sqrt(1. + model.mu)

    def norm(vector):
        return float(np.linalg.norm(weight*vector))

    rows = []
    for eta in ETAS:
        eps = eta**3
        log = np.log(1./eta)
        dv = eta**2*jets.D*fold.vel+eps*log*jets.Y
        du = np.r_[0., co.o.Dv @ dv]
        for tol in RADAU_RTOLS:
            direct = physical(model, co, eta, tol=tol)
            time, u, v, speed, _ = physical_section(mid, co, eta, tol=tol)
            end_time, end_u, end_v = finish(model, fold, u, eps=eps,
                                            start_v=v, start_t=time)
            result = dict(
                rank=RANK, grid=grid, eta=eta, eps=eps, rtol=tol,
                speed_at_switch=speed, speed_at_exit=(model.fast(end_u)-end_v)[0],
                direct_T=direct["err_T"], direct_v=direct["err_v"],
                direct_u=direct["err_u"], direct_mean_defect=direct["mean_defect"],
                matched_T=end_time-jets.D/eta-jets.J*log-co.CT,
                matched_v=norm((end_v-fold.v-dv)/eps-co.Cv),
                matched_u=norm((end_u-frozen_end-du)/eps-co.Cu),
                frozen_difference=norm(frozen_end-co.o.u),
                unit_perturbation=1.e-14/eps)
            rows.append(result)
            print(grid, eta, tol, result, flush=True)
    return rows


def main():
    rows = evaluate(3*RANK+1)+evaluate(4*RANK)
    result = dict(rank=RANK, switch=SECTION, final_rtol=FINAL_RTOL,
                  final_atol=FINAL_RTOL*1.e-4, rows=rows)
    (ROOT/"output"/"sensitivity.json").write_text(
        json.dumps(result, indent=2, allow_nan=False)+"\n")


if __name__ == "__main__":
    main()
