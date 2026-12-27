module

public import Solution.Incoming.LinearLower
public import Solution.Incoming.TrackingAv

@[expose] public section

/-! # Elliptic inverse along the graph tangent

The stable resolvent annihilates the tangent. An input in this
direction therefore changes the solution by exactly its scalar
quotient by the derivative of the mean speed.
-/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model}

lemma stable_tangent_zero (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    let U := deriv (fun s => graphU p hL gp n s v) a
    solveStableNeg1CLM hL gp n a v (invQCLM p U) = 0 := by
  intro U
  have hp : proj n U = U := proj_deriv_graphU_a hL gp n a hv
  have hmean : inner ℝ (invQCLM p U) (flat 1) = 1 := by
    rw [← L2Inner_eq_inner_invQ,tsum_eq_single 0]
    · simpa [coef,q_zero,flat_apply,avg,U] using avg_deriv_graphU_a hL gp n a hv
    · intro j hj
      simp [coef,flat_apply,hj]
  have hrhs : -negLapInvNeg1 p hL (proj n (invQCLM p U)) +
      (inner ℝ (invQCLM p U) (flat 1)) • negLapInv p hL U = 0 := by
    rw [← invQCLM_proj_comm,hp,negLapInvNeg1_invQ,hmean,one_smul,neg_add_cancel]
  rw [solveStableNeg1CLM_apply]
  dsimp only [solveStableNeg1]
  split
  · apply norm_le_zero_iff.mp
    exact (norm_linFix_le _ _ _).trans (by rw [hrhs,norm_zero,mul_zero])
  · rfl

lemma solveLin_shift (fc : FoldChartParams p) (n : ℕ) {v : X}
    (hon : onLower p n (buildChart fc n) v) (w : X) (d : ℝ) :
    let g := buildChart fc n
    let U := deriv (fun s => g.U s v) (g.low v)
    let A := deriv (fun s => speed p n g s v) (g.low v)
    solveLin fc n v (w + d • U) = solveLin fc n v w + (d / A) • U := by
  intro g U A
  let gp := fc.fb.gp
  let S := solveStableNeg1CLM fc.fb.hL gp n (g.low v) v
  have hv : ‖v‖ < gp.R_g := by
    have hv' : ‖v‖ < fc.V_c := hon.1.2.1
    exact lt_of_lt_of_le (lt_of_lt_of_le (show ‖v‖ < fc.fb.V₀ by
      linarith only [hv',fc.hV_eq,fc.fb.hV₀_pos]) fc.fb.hV₀_le) gp.hV_le_R
  have hU : S (invQCLM p U) = 0 :=
    stable_tangent_zero fc.fb.hL gp n (g.low v) hv
  have hz : solveStableNeg1 fc.fb.hL gp n (g.low v) v (invQCLM p (-(w + d • U))) =
      solveStableNeg1 fc.fb.hL gp n (g.low v) v (invQCLM p (-w)) := by
    rw [← solveStableNeg1CLM_apply,← solveStableNeg1CLM_apply]
    change S (invQCLM p (-(w + d • U))) = S (invQCLM p (-w))
    rw [map_neg,map_add,map_smul,map_neg,map_add,map_smul,hU,smul_zero,add_zero,map_neg,map_neg]
  have hm : avg (w + d • U) = avg w + d := by
    have h1 : avgCLM U = 1 := avg_deriv_graphU_a fc.fb.hL gp n (g.low v) hv
    change avgCLM (w + d • U) = _
    rw [map_add,map_smul,h1,smul_eq_mul,mul_one]
    rfl
  dsimp only [solveLin]
  rw [hz,hm,add_sub_right_comm,add_div,add_smul,add_right_comm]

/-- Only the second summand below needs the general inverse bound.
The derivative of the selector has been separated out before applying
the inverse. -/
def stableDrift (fc : FoldChartParams p) (n : ℕ) (v ξ : X) : X :=
  let g := buildChart fc n
  let hL := fc.fb.hL
  let gp := fc.fb.gp
  let a := g.low v
  solveStableNeg1CLM hL gp n a v (mulXNeg1CLM p hL n (graphFv p hL gp n a v) ξ)

lemma drift_split (fc : FoldChartParams p) (n : ℕ) {v V : X}
    (hon : onLower p n (buildChart fc n) v) (hh : 0 < (buildChart fc n).height v)
    (hp : proj n V = V) :
    let g := buildChart fc n
    let U := deriv (fun s => g.U s v) (g.low v)
    duNeg1 fc n v (invQCLM p V) =
      (fderiv ℝ g.low v V) • U + stableDrift fc n v (invQCLM p V) := by
  intro g U
  have ha : |g.low v| < fc.fb.gp.A_g := by
    have ha' : |g.low v| < fc.A_c := hon.2.1
    exact lt_of_lt_of_le (by linarith only [ha',fc.hA_eq,fc.fb.hA₀_pos]) fc.fb.hA₀_le
  have hv : ‖v‖ < fc.fb.gp.V_g := by
    have hv' : ‖v‖ < fc.V_c := hon.1.2.1
    exact lt_of_lt_of_le (by linarith only [hv',fc.hV_eq,fc.fb.hV₀_pos]) fc.fb.hV₀_le
  rw [duNeg1_eq_AvNeg1]
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,smul_eq_mul]
  rw [AvNeg1_invQ_eq_fderiv_speed fc n ha hv hon.2.2.1 hp,fderiv_low_eq fc n hon hh hp,
    div_eq_mul_inv,neg_mul,neg_mul,mul_comm]
  rfl

theorem inverse_drift_split (fc : FoldChartParams p) (n : ℕ) {v V : X}
    (hon : onLower p n (buildChart fc n) v) (hh : 0 < (buildChart fc n).height v)
    (hp : proj n V = V) (f : X) :
    let g := buildChart fc n
    let U := deriv (fun s => g.U s v) (g.low v)
    let A := deriv (fun s => speed p n g s v) (g.low v)
    solveLin fc n v (duNeg1 fc n v (invQCLM p V) - f) =
      solveLin fc n v (stableDrift fc n v (invQCLM p V) - f) + (fderiv ℝ g.low v V / A) • U := by
  intro g U A
  rw [drift_split fc n hon hh hp,add_comm,add_sub_right_comm,solveLin_shift fc n hon]

end FoldExit.Incoming
