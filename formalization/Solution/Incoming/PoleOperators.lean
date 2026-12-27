module

public import Solution.Incoming.PoleEstimate
public import Solution.Incoming.PathSource

@[expose] public section

/-! # Bounds for the incoming elliptic and differential operators -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {n : ℕ} {B : Box}
    {b c σ : ℝ} {z : Contact} {w : X}

private lemma compare_sqrt {r H A C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hH : r/4 ≤ H) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    (A + C * Real.sqrt H) / Real.sqrt H ≤ (2*A + C) / Real.sqrt r := by
  have hs := Real.sqrt_pos.mpr hr
  have hH' := Real.sqrt_pos.mpr ((by positivity : 0 < r/4).trans_le hH)
  have h : Real.sqrt r / 2 ≤ Real.sqrt H := by
    have h := Real.sqrt_le_sqrt hH
    rw [Real.sqrt_div hr.le,show Real.sqrt 4 = 2 by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num] at h
    exact h
  rw [add_div,mul_div_cancel_right₀ _ hH'.ne',add_div]
  refine add_le_add ?_ (le_div_self hC hs (Real.sqrt_le_one.mpr hr1))
  rw [div_le_div_iff₀ hH' hs]
  linarith only [mul_le_mul_of_nonneg_left h hA]

def invStableBound (p : Model) := 2 * (1 + (9 / 4) * (μ p 1)⁻¹)

def invLinearBound (fc : FoldChartParams p) :=
  let S := invStableBound p
  let gp := fc.fb.gp
  let a := (5/12:ℝ) * Real.sqrt (4/11)
  2 * ((5/4) * (1 + gp.C₁ * gp.R_g * S) / a) + S

def driftBound (ip : IncomingParams p) :=
  invStableBound p * (‖mulXCLM p ip.rp.fc.fb.hL‖ * ip.M_fv)

def lowerBoundCoeff (ip : IncomingParams p) :=
  let S := invStableBound p
  let gp := ip.rp.fc.fb.gp
  let a := (5/12:ℝ) * Real.sqrt (4/11)
  let U := ‖mulXCLM p ip.rp.fc.fb.hL‖
  2 * ((5/4) * ((gp.C₁ * gp.R_g * S + 1) * U * ip.M_fv) / a) + S * U * ip.M_fv

lemma pole_coefficients (ip : IncomingParams p) :
    0 ≤ invLinearBound ip.rp.fc ∧ 0 ≤ driftBound ip ∧ 0 ≤ lowerBoundCoeff ip := by
  have := mu_pos ip.rp.fc.fb.hL one_pos
  have := ip.rp.fc.fb.gp.hC₁_pos
  have := ip.rp.fc.fb.gp.hR_pos
  have := ip.hM_fv_nn
  simp only [invLinearBound,driftBound,lowerBoundCoeff,invStableBound]
  exact ⟨by positivity, by positivity, by positivity⟩

lemma solveLin_sqrt (fc : FoldChartParams p) (n : ℕ) {v : X}
    (hon : onLower p n (buildChart fc n) v)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hH : r/4 ≤ (buildChart fc n).height v) (f : X) :
    ‖solveLin fc n v f‖ ≤ (invLinearBound fc / Real.sqrt r) * ‖f‖ := by
  have hh := (by positivity : 0 < r/4).trans_le hH
  have := mu_pos fc.fb.hL one_pos
  have := fc.fb.gp.hC₁_pos
  have := fc.fb.gp.hR_pos
  refine (norm_solveLin_le fc n (w := f) hon hh).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact compare_sqrt hr hr1 hH (by positivity) (by positivity)

lemma stableDrift_bound {v : X} (hon : onLower p n (buildChart ip.rp.fc n) v)
    (hv : ‖v‖ < D.R) (ha : |(buildChart ip.rp.fc n).low v| < D.R) (ξ : X) :
    ‖stableDrift ip.rp.fc n v ξ‖ ≤ driftBound ip * ‖ξ‖ := by
  let fc := ip.rp.fc
  let gp := fc.fb.gp
  let a := (buildChart fc n).low v
  let H := graphFv p fc.fb.hL gp n a v
  let S := solveStableNeg1CLM fc.fb.hL gp n a v
  let M := mulXNeg1CLM p fc.fb.hL n H
  have ha' : |a| < gp.A_g := by
    have h : |a| < fc.A_c := hon.2.1
    exact lt_of_lt_of_le (by linarith only [h,fc.hA_eq,fc.fb.hA₀_pos]) fc.fb.hA₀_le
  have hv' : ‖v‖ < gp.V_g := by
    have h : ‖v‖ < fc.V_c := hon.1.2.1
    exact lt_of_lt_of_le (by linarith only [h,fc.hV_eq,fc.fb.hV₀_pos]) fc.fb.hV₀_le
  have hH : ‖H‖ ≤ ip.M_fv :=
    ip.hFv_bd n a v (ha.trans_le D.hinc) (hv.trans_le D.hinc) (D.graph n ha hv)
  have hM : ‖M‖ ≤ ‖mulXCLM p fc.fb.hL‖ * ip.M_fv :=
    (norm_mulXNeg1CLM_le p fc.fb.hL n H).trans (mul_le_mul_of_nonneg_left hH (norm_nonneg (mulXCLM p fc.fb.hL)))
  have hS : ‖S‖ ≤ invStableBound p := norm_solveStableNeg1CLM_le fc.fb.hL gp n ha' hv'
  exact ((S.comp M).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right
    ((S.opNorm_comp_le M).trans (mul_le_mul hS hM (norm_nonneg _) ((norm_nonneg _).trans hS)))
    (norm_nonneg _))

lemma lower_sqrt {v : X} (hon : onLower p n (buildChart ip.rp.fc n) v)
    (hv : ‖v‖ < D.R) (ha : |(buildChart ip.rp.fc n).low v| < D.R)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hH : r/4 ≤ (buildChart ip.rp.fc n).height v)
    {Y : X} (hp : proj n Y = Y) :
    ‖fderiv ℝ (buildChart ip.rp.fc n).lower v Y‖ ≤ (lowerBoundCoeff ip / Real.sqrt r) * ‖Y‖ := by
  have hh := (by positivity : 0 < r/4).trans_le hH
  have hF := ip.hFv_bd n _ v (ha.trans_le D.hinc) (hv.trans_le D.hinc) (D.graph n ha hv)
  have := mu_pos ip.rp.fc.fb.hL one_pos
  have := ip.rp.fc.fb.gp.hC₁_pos
  have := ip.rp.fc.fb.gp.hR_pos
  have := ip.hM_fv_nn
  refine (norm_fderiv_lower_le_invQ ip.rp.fc n hon hh hp ip.hM_fv_nn hF).trans
    (mul_le_mul ?_ (norm_invQCLM_le p Y) (norm_nonneg _) (div_nonneg
      (pole_coefficients ip).2.2 (Real.sqrt_nonneg _)))
  exact compare_sqrt hr hr1 hH (by positivity) (by positivity)

def jointSlow (p : Model) (n : ℕ) (y : ℝ × X × X) := G p n y.1 y.2.1 y.2.2

lemma slow_derivative_sqrt {v : X} (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (hon : onLower p n (buildChart ip.rp.fc n) v)
    (hv : ‖v‖ < D.R) (ha : |(buildChart ip.rp.fc n).low v| < D.R)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hH : r/4 ≤ (buildChart ip.rp.fc n).height v)
    {Y : X} (hp : proj n Y = Y)
    {M : ℝ} (hM : ‖fderiv ℝ (jointSlow p n) (0,(buildChart ip.rp.fc n).lower v,v)‖ ≤ M) :
    ‖fderiv ℝ (slow p n (buildChart ip.rp.fc n)) v Y‖ ≤
      (M * (lowerBoundCoeff ip + 1)) * ‖Y‖ / Real.sqrt r := by
  let g := buildChart ip.rp.fc n
  have hh := (by positivity : 0 < r/4).trans_le hH
  have hinv := (hc.2.2.2.2.2.2 _ hon.1 _ hon.2.1).1
  have hU : DifferentiableAt ℝ g.lower v :=
    (hinv.2.2.2.2.1.differentiableAt (by norm_num)).comp
      (f := fun x : X => (g.low x,x)) v
      (((hon.2.2.2.2.2.2 hh).2.1.differentiableAt (by norm_num)).prodMk differentiableAt_id)
  have hG : DifferentiableAt ℝ (jointSlow p n) (0,g.lower v,v) :=
    (contDiffAt_G ip.rp.fc.fb.hL n hinv.2.2.2.1).differentiableAt (by simp)
  have heq := (hG.hasFDerivAt.comp (f := fun x => ((0:ℝ),g.lower x,x)) v
    ((hasFDerivAt_const (0:ℝ) v).prodMk (hU.hasFDerivAt.prodMk (hasFDerivAt_id _)))).fderiv
  have hpt := congrArg (fun A : X →L[ℝ] X => A Y) heq
  change fderiv ℝ (slow p n g) v Y =
    fderiv ℝ (jointSlow p n) (0,g.lower v,v) (0,fderiv ℝ g.lower v Y,Y) at hpt
  rw [hpt]
  have h0 := (pole_coefficients ip).2.2
  have h1 := lower_sqrt (D := D) hon hv ha hr hr1 hH hp
  have hs := Real.sqrt_pos.mpr hr
  refine ((fderiv ℝ (jointSlow p n) (0,g.lower v,v)).le_opNorm _).trans ?_
  rw [mul_assoc M,mul_div_assoc M]
  refine mul_le_mul hM ?_ (norm_nonneg _) ((norm_nonneg _).trans hM)
  rw [Prod.norm_def,Prod.norm_def,norm_zero,add_mul,one_mul,add_div]
  exact max_le (by positivity) (max_le
    (h1.trans (by rw [div_mul_eq_mul_div]; exact le_add_of_nonneg_right (by positivity)))
    ((le_div_self (norm_nonneg _) hs (Real.sqrt_le_one.mpr hr1)).trans
      (le_add_of_nonneg_left (by positivity))))

end FoldExit.Incoming
