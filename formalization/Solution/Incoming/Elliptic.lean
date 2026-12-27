module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.Algebra
public import Solution.Spectral.BridgeCore
public import Solution.Spectral.BridgeRecon
public import Solution.Spectral.Bridge
public import Solution.PDE.Mild
public import Solution.Geometry.BanachScale
public import Solution.Geometry.Graph
public import Solution.Geometry.FoldBounds
public import Solution.Geometry.FoldChart
public import Solution.Geometry.Fold
public import Solution.Geometry.Reduced
import all Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! # Weak `X⁻¹` Elliptic Operators and Graph Derivative (Section 4 Helper)

Rank-uniform (`n : ℕ`, including PDE `n = 0` and `n = 1`):
- `invQCLM`, `lapToNeg1`, `negLapInv`, `negLapInvNeg1` via `diagCLM`
- `L2Inner_eq_inner_invQ`, `abs_L2Inner_le_invQ`
- `mulX`, `mulXCLM`, `mulXNeg1CLM` (via Hilbert adjoint of `P_n ∘ M_w ∘ P_n`)
- `fderiv_F_u_eq_mulX`, `fderiv_F_v_eq_mulX`, `invQCLM_fderiv_F_v`, `avg_fderiv_F_v_eq_inner`
- `solveStableNeg1` and its exact PDE / `X` bound
- `duNeg1` / `norm_fderiv_lower_le_invQ` (for `Tracking.lean` and `FinitePart.lean`)
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff NNReal

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

/-! ### 1. Diagonal Sobolev / elliptic operators on `X` -/

def invQCLM (p : Model) : X →L[ℝ] X :=
  diagCLM (fun j => (q p j)⁻¹) 1 zero_le_one fun j => by
    rw [abs_of_pos (inv_pos.mpr (q_pos p j))]
    exact inv_le_one_of_one_le₀ (q_ge_one p j)

lemma invQCLM_apply (p : Model) (u : X) (j : ℕ) : invQCLM p u j = u j / q p j := by
  simp [invQCLM, diagCLM_apply, div_eq_mul_inv, mul_comm]

lemma norm_invQCLM_le (p : Model) (u : X) : ‖invQCLM p u‖ ≤ ‖u‖ :=
  ((invQCLM p).le_opNorm u).trans
    ((mul_le_mul_of_nonneg_right
      (norm_diagCLM_le (fun j => (q p j)⁻¹) 1 zero_le_one fun j => by
        rw [abs_of_pos (inv_pos.mpr (q_pos p j))]; exact inv_le_one_of_one_le₀ (q_ge_one p j))
      (norm_nonneg u)).trans_eq (one_mul _))

def lapToNeg1 (p : Model) : X →L[ℝ] X :=
  diagCLM (fun j => -(μ p j / q p j)) 1 zero_le_one fun j => by
    rw [abs_neg, abs_of_nonneg (div_nonneg (mu_nonneg p j) (q_pos p j).le), div_le_one (q_pos p j)]
    unfold q; linarith

lemma lapToNeg1_apply (p : Model) (u : X) (j : ℕ) :
    lapToNeg1 p u j = -(μ p j / q p j) * u j := by
  simp [lapToNeg1, diagCLM_apply]

lemma norm_lapToNeg1_le (p : Model) (u : X) : ‖lapToNeg1 p u‖ ≤ ‖u‖ :=
  ((lapToNeg1 p).le_opNorm u).trans
    ((mul_le_mul_of_nonneg_right
      (norm_diagCLM_le (fun j => -(μ p j / q p j)) 1 zero_le_one fun j => by
        rw [abs_neg, abs_of_nonneg (div_nonneg (mu_nonneg p j) (q_pos p j).le), div_le_one (q_pos p j)]
        unfold q; linarith)
      (norm_nonneg u)).trans_eq (one_mul _))

lemma invQCLM_of_lap {p : Model} {v w : X} (h : lap p v w) :
    invQCLM p w = lapToNeg1 p v := by
  ext j; rw [invQCLM_apply, lapToNeg1_apply, h j]; ring

lemma invQCLM_proj_comm (p : Model) (n : ℕ) (u : X) :
    invQCLM p (proj n u) = proj n (invQCLM p u) := by
  ext j; simp only [invQCLM_apply, proj_apply]; split_ifs <;> simp

lemma L2Inner_eq_inner_invQ (p : Model) (h φ : X) :
    (∑' j : ℕ, coef p h j * coef p φ j) = inner ℝ (invQCLM p h) φ := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  rw [invQCLM_apply]
  change coef p h j * coef p φ j = φ j * (h j / q p j)
  unfold coef
  have hq : 0 < q p j := q_pos p j
  rw [show h j / Real.sqrt (q p j) * (φ j / Real.sqrt (q p j)) =
      h j * φ j / (Real.sqrt (q p j) * Real.sqrt (q p j)) by ring,
    Real.mul_self_sqrt hq.le]
  ring

lemma abs_L2Inner_le_invQ (p : Model) (h φ : X) :
    |∑' j : ℕ, coef p h j * coef p φ j| ≤ ‖invQCLM p h‖ * ‖φ‖ := by
  rw [L2Inner_eq_inner_invQ]; exact abs_real_inner_le_norm _ _

def negLapInv (p : Model) (hL : 0 < p.L) : X →L[ℝ] X :=
  diagCLM (fun j => if j = 0 then 0 else -(μ p j)⁻¹) (μ p 1)⁻¹
    (inv_nonneg.mpr (mu_pos hL one_pos).le) fun j => by
      by_cases hj : j = 0
      · simp [hj, (mu_pos hL one_pos).le]
      · simp only [hj, ↓reduceIte, abs_neg,
          abs_of_pos (inv_pos.mpr (mu_pos hL (Nat.pos_of_ne_zero hj)))]
        exact inv_anti₀ (mu_pos hL one_pos) (mu_one_le (Nat.pos_of_ne_zero hj))

lemma negLapInv_apply {p : Model} (hL : 0 < p.L) (w : X) (j : ℕ) :
    negLapInv p hL w j = if j = 0 then 0 else -w j / μ p j := by
  simp only [negLapInv, diagCLM_apply]; split_ifs <;> ring

lemma norm_negLapInv_le {p : Model} (hL : 0 < p.L) :
    ‖negLapInv p hL‖ ≤ (μ p 1)⁻¹ :=
  norm_diagCLM_le _ _ _ _

lemma avg_negLapInv {p : Model} (hL : 0 < p.L) (w : X) : avg (negLapInv p hL w) = 0 := by
  change negLapInv p hL w 0 = 0; simp [negLapInv_apply]

lemma proj_negLapInv {p : Model} (hL : 0 < p.L) (n : ℕ) (w : X) :
    proj n (negLapInv p hL w) = negLapInv p hL (proj n w) := by
  ext j; simp only [proj_apply, negLapInv_apply]
  by_cases hj : j = 0 <;> by_cases h : n = 0 ∨ j < n <;> simp [hj, h]

lemma lap_negLapInv {p : Model} (hL : 0 < p.L) {w : X} (hw : avg w = 0) :
    lap p (negLapInv p hL w) w := fun j => by
  rw [negLapInv_apply]; by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte, mu_zero, neg_zero, zero_mul]; exact hw
  · simp only [hj, ↓reduceIte]
    have hμ : μ p j ≠ 0 := (mu_pos hL (Nat.pos_of_ne_zero hj)).ne'
    field_simp [hμ]

lemma eq_negLapInv_of_lap {p : Model} (hL : 0 < p.L) {z w : X}
    (hz : avg z = 0) (hlap : lap p z w) : z = negLapInv p hL w := by
  ext j; rw [negLapInv_apply]; by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte]; exact hz
  · simp only [hj, ↓reduceIte]
    have hμ : μ p j ≠ 0 := (mu_pos hL (Nat.pos_of_ne_zero hj)).ne'
    have := hlap j; field_simp [hμ] at this ⊢; linarith

def negLapInvNeg1 (p : Model) (hL : 0 < p.L) : X →L[ℝ] X :=
  diagCLM (fun j => if j = 0 then 0 else -(q p j / μ p j)) (1 + (μ p 1)⁻¹)
    (by have := mu_pos hL one_pos; positivity) fun j => by
      by_cases hj : j = 0
      · simp [hj]; have := mu_pos hL one_pos; positivity
      · have hμ : 0 < μ p j := mu_pos hL (Nat.pos_of_ne_zero hj)
        simp only [hj, ↓reduceIte, abs_neg, abs_of_pos (div_pos (q_pos p j) hμ)]
        have heq : q p j / μ p j = 1 + (μ p j)⁻¹ := by unfold q; field_simp [hμ.ne']; ring
        rw [heq]; have := inv_anti₀ (mu_pos hL one_pos) (mu_one_le (Nat.pos_of_ne_zero hj)); linarith

lemma negLapInvNeg1_invQ {p : Model} (hL : 0 < p.L) (w : X) :
    negLapInvNeg1 p hL (invQCLM p w) = negLapInv p hL w := by
  ext j; simp only [negLapInvNeg1, diagCLM_apply, invQCLM_apply, negLapInv_apply]
  by_cases hj : j = 0
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    have hq : q p j ≠ 0 := (q_pos p j).ne'
    field_simp [hq]

lemma norm_negLapInvNeg1_le {p : Model} (hL : 0 < p.L) :
    ‖negLapInvNeg1 p hL‖ ≤ 1 + (μ p 1)⁻¹ :=
  norm_diagCLM_le _ _ _ _

lemma avg_negLapInvNeg1 {p : Model} (hL : 0 < p.L) (ξ : X) : avg (negLapInvNeg1 p hL ξ) = 0 := by
  change negLapInvNeg1 p hL ξ 0 = 0; simp [negLapInvNeg1, diagCLM_apply]

lemma proj_negLapInvNeg1 {p : Model} (hL : 0 < p.L) (n : ℕ) (ξ : X) :
    proj n (negLapInvNeg1 p hL ξ) = negLapInvNeg1 p hL (proj n ξ) := by
  ext j; simp only [proj_apply, negLapInvNeg1, diagCLM_apply]
  by_cases hj : j = 0 <;> by_cases h : n = 0 ∨ j < n <;> simp [hj, h]

/-! ### 2. Pointwise multiplication on `X`, `L²` self-adjointness, and `X⁻¹` adjoint -/

def prodReact : Reaction := fun z => z.1 * z.2.1

private lemma contDiff_prodReact : ContDiff ℝ ∞ prodReact :=
  contDiff_fst.mul (contDiff_fst.comp contDiff_snd)

def mulX (p : Model) (w y : X) : X :=
  bundle (pointwise p prodReact 0 w y)

lemma mulX_mem (p : Model) (hL : 0 < p.L) (w y : X) :
    Memℓp (pointwise p prodReact 0 w y) 2 :=
  (pointwise_eq_reconCLM hL (r := prodReact) (e := 0) (u := w) (v := y)
    (fun _ _ => contDiff_prodReact.contDiffAt.of_le (by simp))).1

def mulXConst (p : Model) : ℝ :=
  4 * (2 * Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹))

private lemma mulX_eq_specMul {p : Model} (hL : 0 < p.L) (w y : X) :
    mulX p w y = specMul p w y := by
  ext m
  rw [mulX, bundle_apply_of_mem (mulX_mem p hL w y) m]
  exact analysis_mul_eq_specMul hL w y m

lemma value_mulX {p : Model} (hL : 0 < p.L) (w y : X) {x : ℝ} (_hx : x ∈ domK p) :
    value p (mulX p w y) x = value p w x * value p y x := by
  rw [mulX_eq_specMul hL w y]; exact value_specMul hL w y x

lemma mulX_comm (p : Model) (w y : X) : mulX p w y = mulX p y w := by
  have hfn : pointwise p prodReact 0 w y = pointwise p prodReact 0 y w :=
    funext fun j => by
      dsimp only [pointwise, analysis, prodReact]
      congr 1; congr 1
      exact intervalIntegral.integral_congr fun x _ => by ring
  unfold mulX; rw [hfn]

lemma mulX_proj_selfAdjoint {p : Model} (hL : 0 < p.L) (n : ℕ) (w y₁ y₂ : X)
    (h1 : proj n y₁ = y₁) (h2 : proj n y₂ = y₂) :
    (∑' j : ℕ, coef p (proj n (mulX p w y₁)) j * coef p y₂ j) =
      ∑' j : ℕ, coef p y₁ j * coef p (proj n (mulX p w y₂)) j := by
  have hinner : ∀ a b : X, proj n b = b →
      (∑' j : ℕ, coef p (proj n (mulX p w a)) j * coef p b j) =
      (∫ x in -(p.L / 2)..(p.L / 2), value p w x * value p a x * value p b x) / p.L :=
    fun a b hb => by
      have hpj : (∑' j : ℕ, coef p (proj n (mulX p w a)) j * coef p b j) =
          ∑' j : ℕ, coef p (mulX p w a) j * coef p b j :=
        tsum_congr fun j => by
          by_cases h : n = 0 ∨ j < n
          · simp [coef, proj_apply, h]
          · have hb0 : b j = 0 := by rw [← hb, proj_apply, ite_eq_right h]
            simp [coef, hb0]
      rw [hpj, tsum_coef_mul_eq_integral hL (mulX p w a) b]
      congr 1; refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by linarith)] at hx
      rw [value_mulX hL w a hx]
  have hcomm : (∑' j : ℕ, coef p y₁ j * coef p (proj n (mulX p w y₂)) j) =
      ∑' j : ℕ, coef p (proj n (mulX p w y₂)) j * coef p y₁ j :=
    tsum_congr fun _ => mul_comm _ _
  rw [hinner y₁ y₂ h2, hcomm, hinner y₂ y₁ h1]
  congr 1; refine intervalIntegral.integral_congr fun _ _ => by ring

lemma norm_mulX_le (p : Model) (hL : 0 < p.L) (w y : X) :
    ‖mulX p w y‖ ≤ mulXConst p * ‖w‖ * ‖y‖ := by
  have hsw : Summable fun j : ℕ => q p j ^ ((1 : ℝ) - 1) * (w j) ^ 2 := by
    simpa [sub_self, Real.rpow_zero, one_mul] using summable_sq w
  have hsy : Summable fun j : ℕ => q p j ^ ((1 : ℝ) - 1) * (y j) ^ 2 := by
    simpa [sub_self, Real.rpow_zero, one_mul] using summable_sq y
  have h := (specMul_bound (p := p) hL (s := 1) zero_le_one w y hsw hsy).2 le_rfl |>.2.2
  rw [normS_one, normS_one, normS_one, ← mulX_eq_specMul hL w y] at h
  have hCL : (2 : ℝ) ^ (1 : ℝ) * (2 * Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)) *
      (‖w‖ * ‖y‖ + ‖w‖ * ‖y‖) = mulXConst p * ‖w‖ * ‖y‖ := by
    unfold mulXConst; rw [Real.rpow_one]; ring
  exact h.trans_eq hCL

lemma mulX_add_left (p : Model) (hL : 0 < p.L) (w₁ w₂ y : X) :
    mulX p (w₁ + w₂) y = mulX p w₁ y + mulX p w₂ y := by
  ext j; unfold mulX
  rw [lp.coeFn_add, Pi.add_apply, bundle_apply_of_mem (mulX_mem p hL _ _),
    bundle_apply_of_mem (mulX_mem p hL _ _), bundle_apply_of_mem (mulX_mem p hL _ _)]
  dsimp only [pointwise, analysis, prodReact]
  have hrew : (fun x => value p (w₁ + w₂) x * value p y x * mode p j x) =
      fun x => value p w₁ x * value p y x * mode p j x + value p w₂ x * value p y x * mode p j x :=
    funext fun x => by rw [value_add hL]; ring
  rw [hrew, intervalIntegral.integral_add
    (f := fun x => value p w₁ x * value p y x * mode p j x)
    (g := fun x => value p w₂ x * value p y x * mode p j x)
    ((((continuous_value hL w₁).mul (continuous_value hL y)).mul (continuous_mode p j)).intervalIntegrable _ _)
    ((((continuous_value hL w₂).mul (continuous_value hL y)).mul (continuous_mode p j)).intervalIntegrable _ _)]
  ring

lemma mulX_smul_left (p : Model) (hL : 0 < p.L) (c : ℝ) (w y : X) :
    mulX p (c • w) y = c • mulX p w y := by
  ext j; unfold mulX
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    bundle_apply_of_mem (mulX_mem p hL _ _), bundle_apply_of_mem (mulX_mem p hL _ _)]
  dsimp only [pointwise, analysis, prodReact]
  have hrew : (fun x => value p (c • w) x * value p y x * mode p j x) =
      fun x => c * (value p w x * value p y x * mode p j x) :=
    funext fun x => by rw [value_smul]; ring
  rw [hrew, intervalIntegral.integral_const_mul]; ring

lemma mulX_add_right (p : Model) (hL : 0 < p.L) (w y₁ y₂ : X) :
    mulX p w (y₁ + y₂) = mulX p w y₁ + mulX p w y₂ := by
  rw [mulX_comm, mulX_add_left p hL, mulX_comm p y₁ w, mulX_comm p y₂ w]

lemma mulX_smul_right (p : Model) (hL : 0 < p.L) (c : ℝ) (w y : X) :
    mulX p w (c • y) = c • mulX p w y := by
  rw [mulX_comm, mulX_smul_left p hL, mulX_comm]

def mulXCLM (p : Model) (hL : 0 < p.L) : X →L[ℝ] X →L[ℝ] X :=
  LinearMap.mkContinuous₂
    { toFun := fun w =>
        { toFun := fun y => mulX p w y
          map_add' := mulX_add_right p hL w
          map_smul' := fun c y => by simp [mulX_smul_right p hL] }
      map_add' := fun w₁ w₂ => by
        apply LinearMap.ext; intro y; exact mulX_add_left p hL w₁ w₂ y
      map_smul' := fun c w => by
        apply LinearMap.ext; intro y; simp [mulX_smul_left p hL] }
    (mulXConst p) (norm_mulX_le p hL)

@[simp] lemma mulXCLM_apply (p : Model) (hL : 0 < p.L) (w y : X) :
    mulXCLM p hL w y = mulX p w y := by
  simp [mulXCLM]

lemma norm_projCLM_le (n : ℕ) : ‖projCLM n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul, projCLM_eq_proj]; exact norm_proj_le n u

/-- `X⁻¹` multiplication operator defined as the Hilbert adjoint of `P_n ∘ M_w ∘ P_n`. -/
def mulXNeg1CLM (p : Model) (hL : 0 < p.L) (n : ℕ) (w : X) : X →L[ℝ] X :=
  ((projCLM n).comp ((mulXCLM p hL w).comp (projCLM n))).adjoint

lemma mulXNeg1CLM_invQ {p : Model} (hL : 0 < p.L) (n : ℕ) (w h : X) (hh : proj n h = h) :
    mulXNeg1CLM p hL n w (invQCLM p h) = invQCLM p (proj n (mulX p w h)) := by
  refine ext_inner_right ℝ fun φ => ?_
  rw [mulXNeg1CLM, ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearMap.comp_apply, projCLM_eq_proj, mulXCLM_apply]
  rw [← L2Inner_eq_inner_invQ, ← L2Inner_eq_inner_invQ]
  rw [← mulX_proj_selfAdjoint hL n w h (proj n φ) hh (proj_idem n φ)]
  refine tsum_congr fun j => ?_
  by_cases hm : n = 0 ∨ j < n
  · simp [coef, proj_apply, hm]
  · simp [coef, proj_apply, hm]

lemma norm_mulXNeg1CLM_le (p : Model) (hL : 0 < p.L) (n : ℕ) (w : X) :
    ‖mulXNeg1CLM p hL n w‖ ≤ ‖mulXCLM p hL‖ * ‖w‖ := by
  rw [mulXNeg1CLM, LinearIsometryEquiv.norm_map]
  calc ‖(projCLM n).comp ((mulXCLM p hL w).comp (projCLM n))‖
      ≤ ‖projCLM n‖ * (‖mulXCLM p hL w‖ * ‖projCLM n‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖mulXCLM p hL w‖ * 1) := by have := norm_projCLM_le n; gcongr
    _ = ‖mulXCLM p hL w‖ := by ring
    _ ≤ ‖mulXCLM p hL‖ * ‖w‖ := (mulXCLM p hL).le_opNorm w

lemma contDiff_mulXNeg1CLM (p : Model) (hL : 0 < p.L) (n : ℕ) :
    ContDiff ℝ ∞ (mulXNeg1CLM p hL n) := by
  let Lcomp : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
    LinearMap.mkContinuous
      { toFun := fun T => (projCLM n).comp (T.comp (projCLM n))
        map_add' := fun _ _ => by ext u; simp
        map_smul' := fun _ _ => by ext u; simp }
      1 fun T => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        calc ‖(projCLM n).comp (T.comp (projCLM n))‖
            ≤ ‖projCLM n‖ * (‖T‖ * ‖projCLM n‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ 1 * (‖T‖ * 1) := by have := norm_projCLM_le n; gcongr
          _ = ‖T‖ := by ring
  let adjCLM : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
    (ContinuousLinearMap.adjoint : (X →L[ℝ] X) ≃ₗᵢ[ℝ] (X →L[ℝ] X)).toLinearIsometry.toContinuousLinearMap
  exact adjCLM.contDiff.comp (Lcomp.contDiff.comp (mulXCLM p hL).contDiff)

private lemma fderiv_F_dir_eq_mulX {p : Model} (hL : 0 < p.L) (e : ℝ) (u v y : X)
    (r : Reaction) (hr : ∀ x ∈ domK p, ContDiffAt ℝ 1 r (value p u x, value p v x, e)) :
    bundle (analysis p fun x => r (value p u x, value p v x, e) * value p y x) =
      mulX p (bundle (pointwise p r e u v)) y := by
  have hmem : Memℓp (pointwise p r e u v) 2 := (pointwise_eq_reconCLM hL hr).1
  have hcont : ContinuousOn (fun x => r (value p u x, value p v x, e)) (domK p) :=
    fun x hx => (ContinuousAt.comp (g := r) (f := fun s : ℝ => (value p u s, value p v s, e))
      (hr x hx).continuousAt
      ((continuous_value hL u).continuousAt.prodMk
        ((continuous_value hL v).continuousAt.prodMk continuousAt_const))).continuousWithinAt
  have hval := value_analysis_eq hL hcont hmem
  have heq_fn : (analysis p fun x => r (value p u x, value p v x, e) * value p y x) =
      pointwise p prodReact 0 (bundle (pointwise p r e u v)) y :=
    funext fun k => by
      dsimp only [pointwise, analysis, prodReact]; congr 1; congr 1
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by linarith)] at hx
      change r (value p u x, value p v x, e) * value p y x * mode p k x =
        value p (bundle (analysis p fun s => r (value p u s, value p v s, e))) x * value p y x * mode p k x
      rw [hval x hx]
  have hm_lhs : Memℓp (analysis p fun x => r (value p u x, value p v x, e) * value p y x) 2 :=
    heq_fn ▸ mulX_mem p hL (bundle (pointwise p r e u v)) y
  ext j
  rw [bundle_apply_of_mem hm_lhs j, mulX,
    bundle_apply_of_mem (mulX_mem p hL (bundle (pointwise p r e u v)) y) j, heq_fn]

lemma fderiv_F_u_eq_mulX {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v y : X} (hs : safe p e u v) :
    fderiv ℝ (fun u' => F p n e u' v) u y =
      proj n (mulX p (bundle (pointwise p (fun z => fderiv ℝ p.f z (1, 0, 0)) e u v)) y) := by
  let r1 : Reaction := fun z => fderiv ℝ p.f z (1, 0, 0)
  have hr : ∀ x ∈ domK p, ContDiffAt ℝ 1 r1 (value p u x, value p v x, e) :=
    fun x hx => ((contDiffAt_f_reaction (hs.1 x hx).1).fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const
  rw [fderiv_F_u hL n hs]; congr 1
  exact fderiv_F_dir_eq_mulX hL e u v y r1 hr

lemma fderiv_F_v_eq_mulX {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v y : X} (hs : safe p e u v) :
    fderiv ℝ (fun v' => F p n e u v') v y =
      proj n (mulX p (bundle (pointwise p (fun z => fderiv ℝ p.f z (0, 1, 0)) e u v)) y) := by
  let r2 : Reaction := fun z => fderiv ℝ p.f z (0, 1, 0)
  have hr : ∀ x ∈ domK p, ContDiffAt ℝ 1 r2 (value p u x, value p v x, e) :=
    fun x hx => ((contDiffAt_f_reaction (hs.1 x hx).1).fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const
  rw [fderiv_F_v hL n hs]; congr 1
  exact fderiv_F_dir_eq_mulX hL e u v y r2 hr

lemma invQCLM_fderiv_F_v {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v h : X}
    (hs : safe p e u v) (hh : proj n h = h) :
    invQCLM p (fderiv ℝ (fun v' => F p n e u v') v h) =
      mulXNeg1CLM p hL n (bundle (pointwise p (fun z => fderiv ℝ p.f z (0, 1, 0)) e u v)) (invQCLM p h) := by
  rw [fderiv_F_v_eq_mulX hL n hs, mulXNeg1CLM_invQ hL n _ h hh]

lemma avg_fderiv_F_v_eq_inner {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v h : X}
    (hs : safe p e u v) (hh : proj n h = h) :
    avg (fderiv ℝ (fun v' => F p n e u v') v h) =
      inner ℝ (mulXNeg1CLM p hL n (bundle (pointwise p (fun z => fderiv ℝ p.f z (0, 1, 0)) e u v)) (invQCLM p h)) (flat 1) := by
  have h1 := L2Inner_eq_inner_invQ p (fderiv ℝ (fun v' => F p n e u v') v h) (flat 1)
  rw [invQCLM_fderiv_F_v hL n hs hh] at h1
  rw [← h1, tsum_eq_single 0]
  · simp [coef, q_zero, flat_apply, avg]
  · intro j hj; simp [coef, flat_apply, hj]

/-! ### 3. Stable elliptic inverse `solveStableNeg1` and weak `X⁻¹` derivative `duNeg1` -/

def graphFu (p : Model) (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (a : ℝ) (v : X) : X :=
  bundle (pointwise p (fun z => fderiv ℝ p.f z (1, 0, 0)) 0 (graphU p hL gp n a v) v)

def graphFv (p : Model) (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (a : ℝ) (v : X) : X :=
  bundle (pointwise p (fun z => fderiv ℝ p.f z (0, 1, 0)) 0 (graphU p hL gp n a v) v)

lemma norm_fderiv_F_u_le_graph {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a : ℝ} {v : X} (ha : |a| < gp.A_g) (hv : ‖v‖ < gp.V_g) :
    ‖fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v)‖ ≤ gp.C₁ * gp.R_g := by
  have hvR : ‖v‖ < gp.R_g := lt_of_lt_of_le hv gp.hV_le_R
  have huR : ‖graphU p hL gp n a v‖ < gp.R_g :=
    lt_trans (norm_graphU_lt hL gp n ha hv) (by linarith [gp.hR_pos])
  have hev : (fun u' => F p n 0 u' v) =ᶠ[𝓝 (graphU p hL gp n a v)]
      fun u' => cutoffNonlin p gp.R_g n (u', v) - proj n v := by
    filter_upwards [(continuous_norm.continuousAt (x := graphU p hL gp n a v)).eventually (gt_mem_nhds huR)] with u' hu'
    exact eq_sub_of_add_eq (gp.hcut_eq n u' v hu'.le hvR).symm
  rw [hev.fderiv_eq, fderiv_sub_const]
  exact gp.hcut_Du n (graphU p hL gp n a v) v hvR

private lemma hasDerivAt_flat_id (a : ℝ) : HasDerivAt flat (flat 1) a := by
  have h := Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_id a)
  exact h

lemma norm_deriv_graphU_a_le {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    ‖deriv (fun b => graphU p hL gp n b v) a‖ ≤ 5 / 4 := by
  have hfl_d : DifferentiableAt ℝ (fun b => graphFluct p hL gp n b v) a :=
    ((contDiffAt_graphFluct_five hL gp n a hv).comp a (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hhd : HasDerivAt (fun b => graphU p hL gp n b v) (flat 1 + deriv (fun b => graphFluct p hL gp n b v) a) a :=
    (hasDerivAt_flat_id a).add hfl_d.hasDerivAt
  rw [hhd.deriv]
  exact (norm_add_le _ _).trans (by rw [Spectral.norm_flat, abs_one]; linarith [norm_deriv_graphFluct_a_le hL gp n a hv])

def transOp (p : Model) (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (a : ℝ) (v : X) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - avgCLM.smulRight (deriv (fun b => graphU p hL gp n b v) a)

lemma norm_transOp_le {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) : ‖transOp p hL gp n a v‖ ≤ 9 / 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
  have hdU := norm_deriv_graphU_a_le hL gp n a hv
  have havg_le : |avg y| ≤ ‖y‖ := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) y 0
  calc ‖transOp p hL gp n a v y‖
      ≤ ‖y‖ + |avg y| * ‖deriv (fun b => graphU p hL gp n b v) a‖ := by
        simp only [transOp, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
        exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs]; rfl)
    _ ≤ ‖y‖ + ‖y‖ * (5 / 4) := by gcongr
    _ = (9 / 4) * ‖y‖ := by ring

lemma norm_stableContr_le {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a : ℝ} {v : X} (ha : |a| < gp.A_g) (hv : ‖v‖ < gp.V_g) :
    ‖(negLapInv p hL).comp ((transOp p hL gp n a v).comp
      (fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v)))‖ ≤ 1 / 2 := by
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hvR : ‖v‖ < gp.R_g := lt_of_lt_of_le hv gp.hV_le_R
  calc _ ≤ ‖negLapInv p hL‖ * (‖transOp p hL gp n a v‖ *
          ‖fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v)‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ (μ p 1)⁻¹ * ((9 / 4) * (gp.C₁ * gp.R_g)) := by
        have h1 := norm_negLapInv_le hL
        have h2 := norm_transOp_le hL gp n a hvR
        have h3 := norm_fderiv_F_u_le_graph hL gp n ha hv
        gcongr
    _ ≤ (μ p 1)⁻¹ * ((9 / 4) * (μ p 1 / 8)) := by
        have hC := gp.hDu_small; gcongr; linarith
    _ = 9 / 32 := by field_simp [hμ1.ne']; ring
    _ ≤ 1 / 2 := by norm_num

/-- Weak `X⁻¹` stable elliptic solver `L_{s}⁻¹ (Q - B_a m) w` for `ξ = invQCLM p w`. -/
def solveStableNeg1 {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) (v : X) (ξ : X) : X :=
  let A_op := -((negLapInv p hL).comp ((transOp p hL gp n a v).comp
    (fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v))))
  let rhs := -negLapInvNeg1 p hL (proj n ξ) +
    (inner ℝ ξ (flat 1)) •
      negLapInv p hL (deriv (fun b => graphU p hL gp n b v) a)
  if h : ‖A_op‖ ≤ 1 / 2 then linFix A_op h rhs else 0

lemma solveStableNeg1_bound {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a : ℝ} {v : X} (ha : |a| < gp.A_g) (hv : ‖v‖ < gp.V_g) (ξ : X) :
    ‖solveStableNeg1 hL gp n a v ξ‖ ≤ 2 * (1 + (9 / 4) * (μ p 1)⁻¹) * ‖ξ‖ := by
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hvR : ‖v‖ < gp.R_g := lt_of_lt_of_le hv gp.hV_le_R
  have hA : ‖-((negLapInv p hL).comp ((transOp p hL gp n a v).comp
      (fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v))))‖ ≤ 1 / 2 := by
    rw [norm_neg]; exact norm_stableContr_le hL gp n ha hv
  have hdU := norm_deriv_graphU_a_le hL gp n a hvR
  dsimp only [solveStableNeg1]
  rw [dite_eq_left hA]
  refine (norm_linFix_le _ hA _).trans ?_
  have h1 : ‖-negLapInvNeg1 p hL (proj n ξ)‖ ≤ (1 + (μ p 1)⁻¹) * ‖ξ‖ := by
    rw [norm_neg]
    exact ((negLapInvNeg1 p hL).le_opNorm _).trans
      (mul_le_mul (norm_negLapInvNeg1_le hL) (norm_proj_le n ξ) (norm_nonneg _) (by positivity))
  have h2 : ‖(inner ℝ ξ (flat 1)) • negLapInv p hL (deriv (fun b => graphU p hL gp n b v) a)‖ ≤
      ((5 / 4) * (μ p 1)⁻¹) * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hi : |inner ℝ ξ (flat 1)| ≤ ‖ξ‖ := by
      calc |inner ℝ ξ (flat 1)| ≤ ‖ξ‖ * ‖flat 1‖ := abs_real_inner_le_norm _ _
        _ = ‖ξ‖ := by rw [Spectral.norm_flat, abs_one, mul_one]
    have hnl : ‖negLapInv p hL (deriv (fun b => graphU p hL gp n b v) a)‖ ≤
        (μ p 1)⁻¹ * ‖deriv (fun b => graphU p hL gp n b v) a‖ :=
      ((negLapInv p hL).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_negLapInv_le hL) (norm_nonneg _))
    calc _ ≤ ‖ξ‖ * ((μ p 1)⁻¹ * ‖deriv (fun b => graphU p hL gp n b v) a‖) := by gcongr
      _ ≤ ‖ξ‖ * ((μ p 1)⁻¹ * (5 / 4)) := by gcongr
      _ = ((5 / 4) * (μ p 1)⁻¹) * ‖ξ‖ := by ring
  have hsum : ‖-negLapInvNeg1 p hL (proj n ξ) +
      (inner ℝ ξ (flat 1)) • negLapInv p hL (deriv (fun b => graphU p hL gp n b v) a)‖ ≤
      (1 + (9 / 4) * (μ p 1)⁻¹) * ‖ξ‖ := by
    calc _ ≤ (1 + (μ p 1)⁻¹) * ‖ξ‖ + ((5 / 4) * (μ p 1)⁻¹) * ‖ξ‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = (1 + (9 / 4) * (μ p 1)⁻¹) * ‖ξ‖ := by ring
  calc 2 * ‖-negLapInvNeg1 p hL (proj n ξ) +
          (inner ℝ ξ (flat 1)) • negLapInv p hL (deriv (fun b => graphU p hL gp n b v) a)‖
      ≤ 2 * ((1 + (9 / 4) * (μ p 1)⁻¹) * ‖ξ‖) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 2 * (1 + (9 / 4) * (μ p 1)⁻¹) * ‖ξ‖ := by ring

lemma solveStableNeg1_invQ {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a : ℝ} {v : X} (ha : |a| < gp.A_g) (hv : ‖v‖ < gp.V_g) {w : X} (hw : proj n w = w) :
    let z := solveStableNeg1 hL gp n a v (invQCLM p w)
    proj n z = z ∧ avg z = 0 ∧
    lap p z (-transOp p hL gp n a v (w + fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v) z)) := by
  let A_op := -((negLapInv p hL).comp ((transOp p hL gp n a v).comp
    (fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v))))
  let rhs := -negLapInvNeg1 p hL (proj n (invQCLM p w)) +
    (inner ℝ (invQCLM p w) (flat 1)) •
      negLapInv p hL (deriv (fun b => graphU p hL gp n b v) a)
  have hA : ‖A_op‖ ≤ 1 / 2 := by dsimp only [A_op]; rw [norm_neg]; exact norm_stableContr_le hL gp n ha hv
  let z := linFix A_op hA rhs
  have hz_eq : solveStableNeg1 hL gp n a v (invQCLM p w) = z := by
    dsimp only [solveStableNeg1, z, A_op, rhs]; rw [dite_eq_left hA]
  change proj n (solveStableNeg1 hL gp n a v (invQCLM p w)) = solveStableNeg1 hL gp n a v (invQCLM p w) ∧
    avg (solveStableNeg1 hL gp n a v (invQCLM p w)) = 0 ∧
    lap p (solveStableNeg1 hL gp n a v (invQCLM p w))
      (-transOp p hL gp n a v (w + fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v)
        (solveStableNeg1 hL gp n a v (invQCLM p w))))
  rw [hz_eq]
  have hfix : z = A_op z + rhs := linFix_eq A_op hA rhs
  have havg_w : inner ℝ (invQCLM p w) (flat 1) = avg w := by
    rw [← L2Inner_eq_inner_invQ, tsum_eq_single 0]
    · simp [coef, q_zero, flat_apply, avg]
    · intro j hj; simp [coef, flat_apply, hj]
  have hU_a_avg : avg (deriv (fun b => graphU p hL gp n b v) a) = 1 := by
    have hfl_d : DifferentiableAt ℝ (fun b => graphFluct p hL gp n b v) a :=
      ((contDiffAt_graphFluct_five hL gp n a (lt_of_lt_of_le hv gp.hV_le_R)).comp a
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
    have hhd : HasDerivAt (fun b => graphU p hL gp n b v) (flat 1 + deriv (fun b => graphFluct p hL gp n b v) a) a :=
      (hasDerivAt_flat_id a).add hfl_d.hasDerivAt
    rw [hhd.deriv]
    have hfl0 : avg (deriv (fun b => graphFluct p hL gp n b v) a) = 0 := by
      have h := (avgCLM.hasFDerivAt.comp_hasDerivAt a hfl_d.hasDerivAt).deriv
      have hc : (avgCLM ∘ fun b => graphFluct p hL gp n b v) = fun _ => 0 :=
        funext fun b => avg_graphFluct hL gp n b (lt_of_lt_of_le hv gp.hV_le_R)
      rw [hc, deriv_const] at h; exact h.symm
    change avg (flat 1) + avg (deriv (fun b => graphFluct p hL gp n b v) a) = 1
    rw [avg_flat, hfl0, add_zero]
  have havg_rhs : avg rhs = 0 := by
    change (-negLapInvNeg1 p hL (proj n (invQCLM p w))) 0 +
      _ * (negLapInv p hL (deriv (fun b => graphU p hL gp n b v) a)) 0 = 0
    rw [lp.coeFn_neg, Pi.neg_apply, show negLapInvNeg1 p hL _ 0 = 0 from avg_negLapInvNeg1 hL _,
      show negLapInv p hL _ 0 = 0 from avg_negLapInv hL _]; ring
  have havg_z : avg z = 0 := by
    rw [show z = A_op z + rhs from hfix]
    change -(negLapInv p hL _) 0 + rhs 0 = 0
    rw [show negLapInv p hL _ 0 = 0 from avg_negLapInv hL _, show rhs 0 = 0 from havg_rhs, neg_zero, add_zero]
  have hU_p : proj n (deriv (fun b => graphU p hL gp n b v) a) = deriv (fun b => graphU p hL gp n b v) a := by
    have hvR : ‖v‖ < gp.R_g := lt_of_lt_of_le hv gp.hV_le_R
    have hfl_d : DifferentiableAt ℝ (fun b => graphFluct p hL gp n b v) a :=
      ((contDiffAt_graphFluct_five hL gp n a hvR).comp a
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
    have hu_hd : HasDerivAt (fun b => graphU p hL gp n b v)
        (flat 1 + deriv (fun b => graphFluct p hL gp n b v) a) a :=
      (hasDerivAt_flat_id a).add hfl_d.hasDerivAt
    have hhd : deriv (fun b => projCLM n (graphU p hL gp n b v)) a =
        projCLM n (deriv (fun b => graphU p hL gp n b v) a) := by
      rw [hu_hd.deriv]; exact ((projCLM n).hasFDerivAt.comp_hasDerivAt a hu_hd).deriv
    have heq : (fun b => projCLM n (graphU p hL gp n b v)) = fun b => graphU p hL gp n b v :=
      funext fun b => by rw [projCLM_eq_proj, proj_graphU hL gp n b hvR]
    rw [heq, projCLM_eq_proj] at hhd; exact hhd.symm
  have hproj_z : proj n z = z := by
    have hp_A : ∀ y, proj n (A_op y) = A_op y := fun y => by
      dsimp only [A_op]
      rw [neg_apply, ← projCLM_eq_proj, map_neg, projCLM_eq_proj,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, proj_negLapInv]
      congr 2; simp only [transOp, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
      have hpF : proj n (fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v) y) =
          fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v) y := by
        rw [fderiv_F_u_eq_mulX hL n (safe_graphU hL gp n ha hv), proj_idem]
      rw [← projCLM_eq_proj, map_sub, map_smul, projCLM_eq_proj, projCLM_eq_proj, hpF, hU_p]
    have hp_rhs : proj n rhs = rhs := by
      dsimp only [rhs]; rw [← projCLM_eq_proj, map_add, map_neg, map_smul, projCLM_eq_proj, projCLM_eq_proj,
        proj_negLapInvNeg1, proj_idem, proj_negLapInv, hU_p]
    rw [show z = A_op z + rhs from hfix, ← projCLM_eq_proj, map_add, projCLM_eq_proj, projCLM_eq_proj, hp_A, hp_rhs]
  have hrhs_eq : rhs = negLapInv p hL (-transOp p hL gp n a v w) := by
    dsimp only [rhs]
    rw [← invQCLM_proj_comm, hw, negLapInvNeg1_invQ, havg_w, ← map_neg, ← map_smul, ← map_add]
    congr 1; simp only [transOp, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
    abel
  have hzeq : z = negLapInv p hL (-transOp p hL gp n a v (w + fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v) z)) := by
    conv_lhs => rw [hfix, hrhs_eq]
    dsimp only [A_op]
    rw [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← map_neg, ← map_add]
    congr 1; rw [map_add]; abel
  have havg_tr : ∀ y, avg (transOp p hL gp n a v y) = 0 := fun y => by
    simp only [transOp, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
    change y 0 - avg y * (deriv (fun b => graphU p hL gp n b v) a) 0 = 0
    rw [show (deriv (fun b => graphU p hL gp n b v) a) 0 = 1 from hU_a_avg]; simp [avg]
  refine ⟨hproj_z, havg_z, ?_⟩
  have hlap := lap_negLapInv hL (w := -transOp p hL gp n a v
      (w + fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v) z)) (by
    set y := transOp p hL gp n a v (w + fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v) z)
    rw [show avg (-y) = -avg y from map_neg avgCLM y, havg_tr, neg_zero])
  rwa [← hzeq] at hlap

/-! ### 4. Utility lemmas, `solveStableNeg1CLM`, and weak `X⁻¹` graph derivative `duNeg1` -/

lemma norm_invQCLM_le_spatial_zero (p : Model) (h : X) :
    ‖invQCLM p h‖ ≤ spatial p 0 h := by
  simp only [spatial, ↓reduceIte]
  rw [← Real.sqrt_sq (norm_nonneg (invQCLM p h)), norm_sq_eq_tsum]
  refine Real.sqrt_le_sqrt ?_
  have hs1 : Summable fun j : ℕ => (invQCLM p h j) ^ 2 := summable_sq _
  have hs2 : Summable fun j : ℕ => (coef p h j) ^ 2 :=
    (summable_sq h).of_nonneg_of_le (fun _ => sq_nonneg _) fun j => by
      unfold coef; rw [div_pow, Real.sq_sqrt (q_pos p j).le]
      exact div_le_self (sq_nonneg _) (q_ge_one p j)
  refine hs1.tsum_le_tsum (fun j => ?_) hs2
  rw [invQCLM_apply]; unfold coef
  rw [div_pow, div_pow, Real.sq_sqrt (q_pos p j).le]
  have hq : 1 ≤ q p j := q_ge_one p j
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)

lemma mulX_flat (p : Model) (hL : 0 < p.L) (c : ℝ) (y : X) :
    mulX p (flat c) y = c • y := by
  have hfn : pointwise p prodReact 0 (flat c) y = fun j => c * y j :=
    funext fun j => by
      dsimp only [pointwise, analysis, prodReact]
      simp_rw [Spectral.value_flat, mul_assoc, intervalIntegral.integral_const_mul]
      rw [show Real.sqrt (q p j) * (c * ∫ x in -(p.L / 2)..(p.L / 2), value p y x * mode p j x) / p.L =
          c * (analysis p (value p y) j) by dsimp only [analysis]; ring,
        analysis_value_eq hL y j]
  ext j; rw [mulX, hfn, bundle_apply_of_mem (hfn ▸ mulX_mem p hL (flat c) y) j]
  simp [lp.coeFn_smul]

lemma mulX_flat_add_Q (p : Model) (hL : 0 < p.L) (w y : X) :
    mulX p w y = avg w • y + mulX p (Q w) y := by
  have hw : w = flat (avg w) + Q w := by simp [Q]
  conv_lhs => rw [hw]
  rw [mulX_add_left p hL, mulX_flat p hL]

lemma norm_mulX_le_split (p : Model) (hL : 0 < p.L) (w y : X) :
    ‖mulX p w y‖ ≤ (|avg w| + ‖mulXCLM p hL‖ * ‖Q w‖) * ‖y‖ := by
  rw [mulX_flat_add_Q p hL]
  calc ‖avg w • y + mulX p (Q w) y‖
      ≤ ‖avg w • y‖ + ‖mulX p (Q w) y‖ := norm_add_le _ _
    _ = |avg w| * ‖y‖ + ‖mulXCLM p hL (Q w) y‖ := by
        rw [norm_smul, Real.norm_eq_abs, mulXCLM_apply]
    _ ≤ |avg w| * ‖y‖ + (‖mulXCLM p hL‖ * ‖Q w‖) * ‖y‖ :=
        add_le_add le_rfl (((mulXCLM p hL (Q w)).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right ((mulXCLM p hL).le_opNorm (Q w)) (norm_nonneg y)))
    _ = (|avg w| + ‖mulXCLM p hL‖ * ‖Q w‖) * ‖y‖ := by ring

/-- Continuous linear wrapper for `solveStableNeg1` on `X⁻¹`. -/
def solveStableNeg1CLM {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) (v : X) : X →L[ℝ] X :=
  let A_op := -((negLapInv p hL).comp ((transOp p hL gp n a v).comp
    (fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v))))
  let rhsCLM : X →L[ℝ] X :=
    -(negLapInvNeg1 p hL).comp (projCLM n) +
      (innerSL ℝ (flat 1)).smulRight (negLapInv p hL (deriv (fun b => graphU p hL gp n b v) a))
  if h : ‖A_op‖ ≤ 1 / 2 then
    LinearMap.mkContinuous
      { toFun := fun ξ => linFix A_op h (rhsCLM ξ)
        map_add' := fun ξ₁ ξ₂ => by
          symm
          exact linFix_unique h (by
            have h1 := linFix_eq A_op h (rhsCLM ξ₁)
            have h2 := linFix_eq A_op h (rhsCLM ξ₂)
            rw [map_add, map_add]
            calc linFix A_op h (rhsCLM ξ₁) + linFix A_op h (rhsCLM ξ₂)
                = (A_op (linFix A_op h (rhsCLM ξ₁)) + rhsCLM ξ₁) +
                  (A_op (linFix A_op h (rhsCLM ξ₂)) + rhsCLM ξ₂) := by rw [← h1, ← h2]
              _ = (A_op (linFix A_op h (rhsCLM ξ₁)) + A_op (linFix A_op h (rhsCLM ξ₂))) +
                  (rhsCLM ξ₁ + rhsCLM ξ₂) := by abel)
        map_smul' := fun c ξ => by
          simp only [RingHom.id_apply]
          symm
          exact linFix_unique h (by
            have h1 := linFix_eq A_op h (rhsCLM ξ)
            rw [map_smul, map_smul, ← smul_add, ← h1]) }
      (2 * ‖rhsCLM‖) fun ξ =>
        (norm_linFix_le A_op h (rhsCLM ξ)).trans (by
          have := rhsCLM.le_opNorm ξ; linarith)
  else 0

lemma solveStableNeg1CLM_apply {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) (v ξ : X) :
    solveStableNeg1CLM hL gp n a v ξ = solveStableNeg1 hL gp n a v ξ := by
  dsimp only [solveStableNeg1CLM, solveStableNeg1]
  by_cases h : ‖-(negLapInv p hL).comp ((transOp p hL gp n a v).comp
      (fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v)))‖ ≤ 1 / 2
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      add_apply, neg_apply, ContinuousLinearMap.comp_apply, projCLM_eq_proj,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [real_inner_comm]
  · rw [dite_eq_right h, dite_eq_right h]; rfl

lemma norm_solveStableNeg1CLM_le {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a : ℝ} {v : X} (ha : |a| < gp.A_g) (hv : ‖v‖ < gp.V_g) :
    ‖solveStableNeg1CLM hL gp n a v‖ ≤ 2 * (1 + (9 / 4) * (μ p 1)⁻¹) :=
  ContinuousLinearMap.opNorm_le_bound _ (by have := mu_pos hL one_pos; positivity) fun ξ => by
    rw [solveStableNeg1CLM_apply]
    exact solveStableNeg1_bound hL gp n ha hv ξ

lemma lap_deriv_graphU_a {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (g : Chart) (hg : g.fluct = graphFluct p hL gp n)
    {a : ℝ} {v : X} (ha : |a| < gp.A_g) (hv : ‖v‖ < gp.V_g) (hsp : speed p n g a v = 0) :
    let u := g.U a v
    let Ua := deriv (fun b => g.U b v) a
    lap p Ua (deriv (fun b => speed p n g b v) a • Ua -
      fderiv ℝ (fun u' => F p n 0 u' v) u Ua) := by
  intro u Ua j
  have hvR : ‖v‖ < gp.R_g := lt_of_lt_of_le hv gp.hV_le_R
  have hU_eq : ∀ b, g.U b v = graphU p hL gp n b v := fun b => by simp [Chart.U, graphU, hg]
  have hUa_hd : HasDerivAt (fun b => g.U b v) Ua a := by
    have hd : DifferentiableAt ℝ (fun b => graphFluct p hL gp n b v) a :=
      ((contDiffAt_graphFluct_five hL gp n a hvR).comp a (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
    have h := (hasDerivAt_flat_id a).add hd.hasDerivAt
    have heq : (fun b => g.U b v) = fun b => flat b + graphFluct p hL gp n b v := funext hU_eq
    have hdU : DifferentiableAt ℝ (fun b => g.U b v) a := by
      have : (fun b => flat b + graphFluct p hL gp n b v) = fun b => g.U b v := heq.symm
      rw [← this]; exact h.differentiableAt
    exact hdU.hasDerivAt
  have hF_d : DifferentiableAt ℝ (fun u' => F p n 0 u' v) u := by
    have hsu : safe p 0 u v := by rw [show u = graphU p hL gp n a v from hU_eq a]; exact safe_graphU hL gp n ha hv
    exact ((contDiffAt_F hL n hsu).comp u
      ((contDiffAt_const (c := (0 : ℝ))).prodMk (contDiffAt_id.prodMk (contDiffAt_const (c := v))))).differentiableAt (by simp)
  have hF_hd := hF_d.hasFDerivAt.comp_hasDerivAt a hUa_hd
  have hA_hd : HasDerivAt (fun b => speed p n g b v)
      (avg (fderiv ℝ (fun u' => F p n 0 u' v) u Ua)) a :=
    avgCLM.hasFDerivAt.comp_hasDerivAt a hF_hd
  have hprod_hd : HasDerivAt (fun b => speed p n g b v * deriv (fun b' => g.U b' v) b j)
      (deriv (fun b => speed p n g b v) a * Ua j +
        speed p n g a v * deriv (fun b => deriv (fun b' => g.U b' v) b j) a) a := by
    have hfl_c : ContDiffAt ℝ 2 (fun b => graphFluct p hL gp n b v) a :=
      ((contDiffAt_graphFluct_five hL gp n a hvR).comp a (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num)
    have hU_c : ContDiffAt ℝ 2 (fun b => g.U b v j) a := by
      have heq : (fun b => g.U b v j) = fun b => coordCLM j (flat b + graphFluct p hL gp n b v) :=
        funext fun b => by rw [hU_eq]; rfl
      rw [heq]
      exact (coordCLM j).contDiff.contDiffAt.comp a
        ((Geometry.flatCLM.contDiff.contDiffAt.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).add hfl_c)
    have hdj : DifferentiableAt ℝ (fun b => deriv (fun b' => g.U b' v) b j) a := by
      have heq : (fun b => deriv (fun b' => g.U b' v) b j) = deriv (fun b' => g.U b' v j) :=
        funext fun b => by
          have hb_hd : DifferentiableAt ℝ (fun b' => g.U b' v) b :=
            ((contDiffAt_graphU_five hL gp n b hvR).comp b (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num) |> fun h => by
              convert h using 1; exact funext hU_eq
          exact (((coordCLM j).hasFDerivAt.comp_hasDerivAt b hb_hd.hasDerivAt).deriv).symm
      rw [heq]
      have hd1 : ContDiffAt ℝ 1 (deriv (fun b' => g.U b' v j)) a :=
        (hU_c.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
      exact hd1.differentiableAt (by norm_num)
    exact (hA_hd.differentiableAt.hasDerivAt).mul hdj.hasDerivAt
  have hinv_ev : ∀ᶠ b in 𝓝 a,
      speed p n g b v * deriv (fun b' => g.U b' v) b j - F p n 0 (g.U b v) v j = -μ p j * g.U b v j := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha)] with b hb
    have hinv := invariantAt_of_fluct_eq hL gp n g hg hb hv
    exact hinv.2.2.2.2.2 j
  have hlhs_hd : HasDerivAt (fun b => speed p n g b v * deriv (fun b' => g.U b' v) b j - F p n 0 (g.U b v) v j)
      (deriv (fun b => speed p n g b v) a * Ua j +
        speed p n g a v * deriv (fun b => deriv (fun b' => g.U b' v) b j) a -
        fderiv ℝ (fun u' => F p n 0 u' v) u Ua j) a :=
    hprod_hd.sub ((coordCLM j).hasFDerivAt.comp_hasDerivAt a hF_hd)
  have hrhs_hd : HasDerivAt (fun b => -μ p j * g.U b v j) (-μ p j * Ua j) a :=
    ((coordCLM j).hasFDerivAt.comp_hasDerivAt a hUa_hd).const_mul (-μ p j)
  have heq := (hlhs_hd.congr_of_eventuallyEq (Filter.EventuallyEq.symm hinv_ev)).unique hrhs_hd
  rw [hsp, zero_mul, add_zero] at heq
  change deriv (fun b => speed p n g b v) a * Ua j - fderiv ℝ (fun u' => F p n 0 u' v) u Ua j = -μ p j * Ua j
  exact heq

/-- The weak `X⁻¹ → X` graph derivative `DU(v)` on the attracting branch (`height v > 0`). -/
def duNeg1 {p : Model} (fc : FoldChartParams p) (n : ℕ) (v : X) : X →L[ℝ] X :=
  let hL := fc.fb.hL
  let gp := fc.fb.gp
  let g := buildChart fc n
  let a := g.low v
  let u := g.U a v
  let Ua := deriv (fun b => g.U b v) a
  let Aa := deriv (fun b => speed p n g b v) a
  let fv := graphFv p hL gp n a v
  let Mfv := mulXNeg1CLM p hL n fv
  let zCLM : X →L[ℝ] X := (solveStableNeg1CLM hL gp n a v).comp Mfv
  let FuCLM : X →L[ℝ] X := fderiv ℝ (fun u' => F p n 0 u' v) u
  let σCLM : X →L[ℝ] ℝ :=
    (-Aa⁻¹) • (avgCLM.comp (FuCLM.comp zCLM) + (innerSL ℝ (flat 1)).comp Mfv)
  σCLM.smulRight Ua + zCLM

private lemma eventually_speed_low_eq_zero_nhds {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v : X} (hon : onLower p n (buildChart fc n) v)
    (hh : 0 < (buildChart fc n).height v) :
    ∀ᶠ v' in 𝓝 v, proj n v' = v' →
      speed p n (buildChart fc n) ((buildChart fc n).low v') v' = 0 := by
  set g := buildChart fc n
  have hB_ρ : max (0 : ℝ) (2 * Real.sqrt 0) < fc.A_c := by simpa using fc.hA_pos
  have hch : chartOK p n g ⟨0, 0, 0, 0⟩ := chartOK_buildChart fc n hB_ρ fc.hV_pos
  have hbr : branch p n g := branch_buildChart fc n
  set a := g.low v
  have ha_Ac : |a| < fc.A_c := hon.2.1
  have hvV : ‖v‖ < fc.V_c := hon.1.2.1
  have hQvZ : ‖Q v‖ < fc.Z_c := hon.1.2.2
  have ha_lt_fold : a < g.fold (Q v) := (hon.2.2.2.2.2.2 hh).1
  set η := min ((g.fold (Q v) - a) / 2) ((a + fc.A_c) / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith [(abs_lt.mp ha_Ac).1])
  have ha_m : -fc.A_c < a - η := by
    have : η ≤ (a + fc.A_c) / 2 := min_le_right _ _; linarith
  have ha_p : a + η < g.fold (Q v) := by
    have : η ≤ (g.fold (Q v) - a) / 2 := min_le_left _ _; linarith
  have havg_eq : avg v = g.hgt a (Q v) :=
    (hch.2.2.2.2.2.2 v hon.1 a ha_Ac).2.1.mp hon.2.2.1
  have hanti := chart_hgt_strictAntiOn fc n hQvZ
  have hgt_m : avg v < g.hgt (a - η) (Q v) := by
    rw [havg_eq]
    exact hanti ⟨ha_m.le, by linarith⟩ ⟨by linarith [(abs_lt.mp ha_Ac).1], ha_lt_fold.le⟩ (by linarith)
  have hgt_p : g.hgt (a + η) (Q v) < avg v := by
    rw [havg_eq]
    exact hanti ⟨by linarith [(abs_lt.mp ha_Ac).1], ha_lt_fold.le⟩ ⟨by linarith, ha_p.le⟩ (by linarith)
  have hQ_c : ContinuousAt Q v := by
    have heq : (Q : X → X) = QCLM := funext fun x => (QCLM_eq_Q x).symm
    exact heq ▸ QCLM.continuous.continuousAt
  have hQp : proj n (Q v) = Q v := by
    ext j; simp only [proj_apply, Q_apply]
    by_cases hj : j = 0
    · subst hj; simp
    · by_cases hm : n = 0 ∨ j < n
      · simp [hm, hj]
      · have h0 : v j = 0 := by rw [← hon.1.1, proj_apply, ite_eq_right hm]
        simp [hm, hj, h0]
  have hfold_c : ContinuousAt (fun v' => g.fold (Q v')) v :=
    ContinuousAt.comp (g := g.fold) (f := Q)
      (hch.2.2.2.2.2.1 (Q v) hQp (by change v 0 - flat (avg v) 0 = 0; simp [avg, flat_apply]) hQvZ).2.2.1.continuousAt
      hQ_c
  have hfold_abs : |g.fold (Q v)| ≤ fc.fb.A₀ / 4 := chart_fold_abs_le fc n hQvZ
  have ha_m0 : |a - η| < fc.fb.A₀ := abs_lt.mpr
    ⟨by linarith [ha_m, fc.hA_eq, fc.fb.hA₀_pos], by linarith [ha_p, (abs_le.mp hfold_abs).2, fc.fb.hA₀_pos]⟩
  have ha_p0 : |a + η| < fc.fb.A₀ := abs_lt.mpr
    ⟨by linarith [ha_m, fc.hA_eq, fc.fb.hA₀_pos], by linarith [ha_p, (abs_le.mp hfold_abs).2, fc.fb.hA₀_pos]⟩
  have hc_m : ContinuousAt (fun v' => g.hgt (a - η) (Q v') - avg v') v :=
    (ContinuousAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun v' : X => (a - η, Q v'))
      (chart_hgt_contDiffAt fc n ha_m0 hQvZ).continuousAt (continuousAt_const.prodMk hQ_c)).sub
      avgCLM.continuous.continuousAt
  have hc_p : ContinuousAt (fun v' => avg v' - g.hgt (a + η) (Q v')) v :=
    avgCLM.continuous.continuousAt.sub
      (ContinuousAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun v' : X => (a + η, Q v'))
        (chart_hgt_contDiffAt fc n ha_p0 hQvZ).continuousAt (continuousAt_const.prodMk hQ_c))
  have h1 : ∀ᶠ v' in 𝓝 v, ‖v'‖ < fc.V_c := continuous_norm.continuousAt.eventually (gt_mem_nhds hvV)
  have h2 : ∀ᶠ v' in 𝓝 v, ‖Q v'‖ < fc.Z_c := (continuous_norm.continuousAt.comp hQ_c).eventually (gt_mem_nhds hQvZ)
  have h3 : ∀ᶠ v' in 𝓝 v, a + η < g.fold (Q v') := hfold_c.eventually (lt_mem_nhds ha_p)
  have h4 : ∀ᶠ v' in 𝓝 v, 0 < g.hgt (a - η) (Q v') - avg v' := hc_m.eventually (lt_mem_nhds (sub_pos.mpr hgt_m))
  have h5 : ∀ᶠ v' in 𝓝 v, 0 < avg v' - g.hgt (a + η) (Q v') := hc_p.eventually (lt_mem_nhds (sub_pos.mpr hgt_p))
  filter_upwards [h1, h2, h3, h4, h5] with v' hv'V hv'Z hfp' hm' hp' hproj'
  have hcont_I : ContinuousOn (fun x => g.hgt x (Q v')) (Icc (a - η) (a + η)) := fun x hx =>
    (ContinuousAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun t : ℝ => (t, Q v'))
      (chart_hgt_contDiffAt fc n
        (abs_lt.mpr ⟨by linarith [ha_m, hx.1, fc.hA_eq, fc.fb.hA₀_pos],
          by linarith [hx.2, hfp', (abs_le.mp (chart_fold_abs_le fc n hv'Z)).2, fc.fb.hA₀_pos]⟩)
        hv'Z).continuousAt
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨a', ha'm, ha'eq⟩ := intermediate_value_Icc' (by linarith : a - η ≤ a + η) hcont_I
    ⟨show g.hgt (a + η) (Q v') ≤ avg v' by linarith, show avg v' ≤ g.hgt (a - η) (Q v') by linarith⟩
  have hfp_hi : g.fold (Q v') ≤ fc.fb.A₀ / 4 := (abs_le.mp (chart_fold_abs_le fc n hv'Z)).2
  have ha'_lt : |a'| < fc.A_c := abs_lt.mpr
    ⟨by linarith [ha_m, ha'm.1], by linarith [ha'm.2, hfp', hfp_hi, fc.hA_eq, fc.fb.hA₀_pos]⟩
  have hin' : inside n g v' := ⟨hproj', hv'V, hv'Z⟩
  have hsp' : speed p n g a' v' = 0 := ((hch.2.2.2.2.2.2 v' hin' a' ha'_lt).2.1).mpr ha'eq.symm
  have hlow' : g.low v' = a' := (hbr v' hin' a' ha'_lt (by linarith [ha'm.2, hfp']) hsp').1
  rwa [hlow']

private lemma eventually_speed_low_eq_zero {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v h : X} (hon : onLower p n (buildChart fc n) v)
    (hh : 0 < (buildChart fc n).height v) (hp : proj n h = h) :
    ∀ᶠ t : ℝ in 𝓝 0, speed p n (buildChart fc n) ((buildChart fc n).low (v + t • h)) (v + t • h) = 0 := by
  have htend : Tendsto (fun t : ℝ => v + t • h) (𝓝 0) (𝓝 v) := by
    have hc : ContinuousAt (fun t : ℝ => v + t • h) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have ht := hc.tendsto; rwa [zero_smul, add_zero] at ht
  exact (htend.eventually (eventually_speed_low_eq_zero_nhds fc n hon hh)).mono fun t ht =>
    ht (by rw [← projCLM_eq_proj, map_add, map_smul, projCLM_eq_proj, projCLM_eq_proj, hon.1.1, hp])

private lemma lap_fderiv_lower {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v h : X} (hon : onLower p n (buildChart fc n) v)
    (hh : 0 < (buildChart fc n).height v) (hp : proj n h = h) :
    let g := buildChart fc n
    let u := g.lower v
    let dh := fderiv ℝ g.lower v h
    lap p dh (-(fderiv ℝ (fun u' => F p n 0 u' v) u dh + fderiv ℝ (fun v' => F p n 0 u v') v h)) := by
  intro g u dh j
  let hL := fc.fb.hL
  let gp := fc.fb.gp
  have ha_Ac : |g.low v| < fc.A_c := hon.2.1
  have hvV : ‖v‖ < fc.V_c := hon.1.2.1
  have ha0 : |g.low v| < fc.fb.A₀ := by linarith [ha_Ac, fc.hA_eq, fc.fb.hA₀_pos]
  have hv0 : ‖v‖ < fc.fb.V₀ := by linarith [hvV, fc.hV_eq, fc.fb.hV₀_pos]
  have ha_gp : |g.low v| < gp.A_g := lt_of_lt_of_le ha0 fc.fb.hA₀_le
  have hv_gp : ‖v‖ < gp.V_g := lt_of_lt_of_le hv0 fc.fb.hV₀_le
  have hv_R : ‖v‖ < gp.R_g := lt_of_lt_of_le hv_gp gp.hV_le_R
  have hlow_d : DifferentiableAt ℝ g.low v := (hon.2.2.2.2.2.2 hh).2.1.differentiableAt (by norm_num)
  have hU_cd : DifferentiableAt ℝ (fun q : ℝ × X => g.U q.1 q.2) (g.low v, v) := by
    change DifferentiableAt ℝ (fun q : ℝ × X => graphU p hL gp n q.1 q.2) (g.low v, v)
    exact (contDiffAt_graphU_five hL gp n (g.low v) hv_R).differentiableAt (by norm_num)
  have hlower_hd : HasFDerivAt g.lower (fderiv ℝ g.lower v) v :=
    (DifferentiableAt.comp (g := fun q : ℝ × X => g.U q.1 q.2) (f := fun w : X => (g.low w, w)) v
      hU_cd (hlow_d.prodMk differentiableAt_id)).hasFDerivAt
  have hs_u : safe p 0 u v := safe_graphU hL gp n ha_gp hv_gp
  have hF_d : DifferentiableAt ℝ (fun q : X × X => F p n 0 q.1 q.2) (u, v) :=
    ((contDiffAt_F hL n hs_u).comp (u, v)
      ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)).differentiableAt (by simp)
  have hline_c : ContinuousAt (fun t : ℝ => v + t • h) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hlow_0 : ContinuousAt g.low (v + (0 : ℝ) • h) := by simpa using hlow_d.continuousAt
  have hlow_ev : ∀ᶠ t : ℝ in 𝓝 0, |g.low (v + t • h)| < gp.A_g :=
    (continuous_abs.continuousAt.comp (ContinuousAt.comp (f := fun t : ℝ => v + t • h) hlow_0 hline_c)).eventually
      (gt_mem_nhds (by simpa using ha_gp))
  have hv_ev : ∀ᶠ t : ℝ in 𝓝 0, ‖v + t • h‖ < gp.V_g :=
    (continuous_norm.continuousAt.comp hline_c).eventually (gt_mem_nhds (by simpa using hv_gp))
  have hev_lap : ∀ᶠ t : ℝ in 𝓝 0,
      -μ p j * g.lower (v + t • h) j = -F p n 0 (g.lower (v + t • h)) (v + t • h) j := by
    filter_upwards [hlow_ev, hv_ev, eventually_speed_low_eq_zero fc n hon hh hp] with t ht_a ht_v ht_sp
    have hinv := (invariantAt_of_fluct_eq hL gp n g rfl ht_a ht_v).2.2.2.2.2 j
    have hsp0 : avg (F p n 0 (g.U (g.low (v + t • h)) (v + t • h)) (v + t • h)) = 0 := ht_sp
    rw [hsp0, zero_smul, zero_sub] at hinv
    exact hinv.symm
  have hline_hd : HasDerivAt (fun t : ℝ => v + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add v
  have hlower_hd' : HasFDerivAt g.lower (fderiv ℝ g.lower v) (v + (0 : ℝ) • h) := by
    simpa using hlower_hd
  have hlow_t : HasDerivAt (fun t : ℝ => g.lower (v + t • h)) dh 0 := by
    have h1 : HasFDerivAt g.lower (fderiv ℝ g.lower v) (v + (0 : ℝ) • h) := by
      rwa [zero_smul, add_zero]
    exact h1.comp_hasDerivAt 0 hline_hd
  have hlhs : HasDerivAt (fun t : ℝ => -μ p j * g.lower (v + t • h) j) (-μ p j * dh j) 0 :=
    ((coordCLM j).hasFDerivAt.comp_hasDerivAt 0 hlow_t).const_mul (-μ p j)
  have hF_t : HasDerivAt (fun t : ℝ => F p n 0 (g.lower (v + t • h)) (v + t • h))
      (fderiv ℝ (fun u' => F p n 0 u' v) u dh + fderiv ℝ (fun v' => F p n 0 u v') v h) 0 := by
    have hF_hd' : HasFDerivAt (fun q : X × X => F p n 0 q.1 q.2)
        (fderiv ℝ (fun q : X × X => F p n 0 q.1 q.2) (u, v))
        (g.lower (v + (0 : ℝ) • h), v + (0 : ℝ) • h) := by
      rw [zero_smul, add_zero]; exact hF_d.hasFDerivAt
    have hc := hF_hd'.comp_hasDerivAt 0 (hlow_t.prodMk hline_hd)
    have hsp_f : fderiv ℝ (fun q : X × X => F p n 0 q.1 q.2) (u, v) (dh, h) =
        fderiv ℝ (fun u' => F p n 0 u' v) u dh + fderiv ℝ (fun v' => F p n 0 u v') v h := by
      have hsplit : (dh, h) = (dh, (0 : X)) + ((0 : X), h) := by ext <;> simp
      rw [hsplit, map_add]
      have hinl : HasFDerivAt (fun u' : X => (u', v)) (ContinuousLinearMap.inl ℝ X X) u :=
        (hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) v u)
      have hinr : HasFDerivAt (fun v' : X => (u, v')) (ContinuousLinearMap.inr ℝ X X) v :=
        (hasFDerivAt_const (𝕜 := ℝ) u v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v)
      have h1' := (hF_d.hasFDerivAt.comp u hinl).fderiv
      have h2' := (hF_d.hasFDerivAt.comp v hinr).fderiv
      have h1 : fderiv ℝ (fun q : X × X => F p n 0 q.1 q.2) (u, v) (dh, 0) =
          fderiv ℝ (fun u' => F p n 0 u' v) u dh :=
        (congrArg (fun T : X →L[ℝ] X => T dh) h1').symm
      have h2 : fderiv ℝ (fun q : X × X => F p n 0 q.1 q.2) (u, v) (0, h) =
          fderiv ℝ (fun v' => F p n 0 u v') v h :=
        (congrArg (fun T : X →L[ℝ] X => T h) h2').symm
      rw [h1, h2]
    exact hc.congr_deriv hsp_f
  have hrhs : HasDerivAt (fun t : ℝ => -F p n 0 (g.lower (v + t • h)) (v + t • h) j)
      (-(fderiv ℝ (fun u' => F p n 0 u' v) u dh + fderiv ℝ (fun v' => F p n 0 u v') v h) j) 0 :=
    ((coordCLM j).hasFDerivAt.comp_hasDerivAt 0 hF_t).neg
  exact (hrhs.congr_of_eventuallyEq hev_lap).unique hlhs

lemma duNeg1_invQ_eq_fderiv_lower {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v h : X} (hon : onLower p n (buildChart fc n) v)
    (hh : 0 < (buildChart fc n).height v) (hp : proj n h = h) :
    duNeg1 fc n v (invQCLM p h) = fderiv ℝ (buildChart fc n).lower v h := by
  let hL := fc.fb.hL
  let gp := fc.fb.gp
  let g := buildChart fc n
  let a := g.low v
  let u := g.U a v
  let Ua := deriv (fun b => g.U b v) a
  let Aa := deriv (fun b => speed p n g b v) a
  have ha_Ac : |a| < fc.A_c := hon.2.1
  have ha0 : |a| < fc.fb.A₀ := by linarith [ha_Ac, fc.hA_eq, fc.fb.hA₀_pos]
  have ha_gp : |a| < gp.A_g := lt_of_lt_of_le ha0 fc.fb.hA₀_le
  have hvV : ‖v‖ < fc.V_c := hon.1.2.1
  have hv0 : ‖v‖ < fc.fb.V₀ := by linarith [hvV, fc.hV_eq, fc.fb.hV₀_pos]
  have hv_gp : ‖v‖ < gp.V_g := lt_of_lt_of_le hv0 fc.fb.hV₀_le
  have hv_R : ‖v‖ < gp.R_g := lt_of_lt_of_le hv_gp gp.hV_le_R
  have hlow_d : DifferentiableAt ℝ g.low v := (hon.2.2.2.2.2.2 hh).2.1.differentiableAt (by norm_num)
  have hAa_neg : Aa < 0 := (hon.2.2.2.2.2.2 hh).2.2
  have hsp : speed p n g a v = 0 := hon.2.2.1
  have hU_cd : DifferentiableAt ℝ (fun q : ℝ × X => g.U q.1 q.2) (a, v) :=
    (contDiffAt_graphU_five hL gp n a hv_R).differentiableAt (by norm_num)
  have hlower_hd : HasFDerivAt g.lower (fderiv ℝ g.lower v) v :=
    (DifferentiableAt.comp (g := fun q : ℝ × X => g.U q.1 q.2) (f := fun w : X => (g.low w, w)) v
      hU_cd (hlow_d.prodMk differentiableAt_id)).hasFDerivAt
  set dh := fderiv ℝ g.lower v h
  set σ_true := avg dh
  set z_true := dh - σ_true • Ua
  have hUa_avg : avg Ua = 1 := by
    have hfl_d : DifferentiableAt ℝ (fun b => graphFluct p hL gp n b v) a :=
      ((contDiffAt_graphFluct_five hL gp n a hv_R).comp a (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
    have hhd : HasDerivAt (fun b => g.U b v) (flat 1 + deriv (fun b => graphFluct p hL gp n b v) a) a :=
      (hasDerivAt_flat_id a).add hfl_d.hasDerivAt
    have hUa_eq : Ua = flat 1 + deriv (fun b => graphFluct p hL gp n b v) a := hhd.deriv
    rw [hUa_eq]
    have hfl0 : avg (deriv (fun b => graphFluct p hL gp n b v) a) = 0 := by
      have h := (avgCLM.hasFDerivAt.comp_hasDerivAt a hfl_d.hasDerivAt).deriv
      have hc : (avgCLM ∘ fun b => graphFluct p hL gp n b v) = fun _ => 0 :=
        funext fun b => avg_graphFluct hL gp n b hv_R
      rw [hc, deriv_const] at h; exact h.symm
    change avg (flat 1) + avg (deriv (fun b => graphFluct p hL gp n b v) a) = 1
    rw [avg_flat, hfl0, add_zero]
  have hz_avg : avg z_true = 0 := by
    change avgCLM (dh - σ_true • Ua) = 0
    rw [map_sub, map_smul, smul_eq_mul]; change avg dh - avg dh * avg Ua = 0
    rw [hUa_avg, mul_one, sub_self]
  have hUa_p : proj n Ua = Ua := by
    have hfl_d : DifferentiableAt ℝ (fun b => graphFluct p hL gp n b v) a :=
      ((contDiffAt_graphFluct_five hL gp n a hv_R).comp a (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
    have hu_hd : HasDerivAt (fun b => graphU p hL gp n b v)
        (flat 1 + deriv (fun b => graphFluct p hL gp n b v) a) a :=
      (hasDerivAt_flat_id a).add hfl_d.hasDerivAt
    have hhd : deriv (fun b => projCLM n (graphU p hL gp n b v)) a =
        projCLM n (deriv (fun b => graphU p hL gp n b v) a) := by
      rw [hu_hd.deriv]; exact ((projCLM n).hasFDerivAt.comp_hasDerivAt a hu_hd).deriv
    have heq : (fun b => projCLM n (graphU p hL gp n b v)) = fun b => graphU p hL gp n b v :=
      funext fun b => by rw [projCLM_eq_proj, proj_graphU hL gp n b hv_R]
    rw [heq, projCLM_eq_proj] at hhd
    exact hhd.symm
  have hdh_p : proj n dh = dh := by
    have hhd : HasFDerivAt (fun w => projCLM n (g.lower w)) ((projCLM n).comp (fderiv ℝ g.lower v)) v :=
      (projCLM n).hasFDerivAt.comp v hlower_hd
    have hev : (fun w => projCLM n (g.lower w)) =ᶠ[𝓝 v] g.lower := by
      filter_upwards [(continuous_norm.continuousAt (x := v)).eventually (gt_mem_nhds hv_gp)] with w hw
      rw [projCLM_eq_proj]; exact proj_graphU hL gp n _ (lt_of_lt_of_le hw gp.hV_le_R)
    have := congrArg (fun T : X →L[ℝ] X => T h) (hlower_hd.unique (hhd.congr_of_eventuallyEq hev.symm))
    simpa [dh, projCLM_eq_proj] using this.symm
  have hz_p : proj n z_true = z_true := by
    dsimp only [z_true]; rw [← projCLM_eq_proj, map_sub, map_smul, projCLM_eq_proj, projCLM_eq_proj, hdh_p, hUa_p]
  set Fu := fderiv ℝ (fun u' => F p n 0 u' v) u
  set Fv := fderiv ℝ (fun v' => F p n 0 u v') v
  have hlap_dh : lap p dh (-(Fu dh + Fv h)) := lap_fderiv_lower fc n hon hh hp
  have hlap_Ua := lap_deriv_graphU_a hL gp n g rfl ha_gp hv_gp hsp
  have hlap_z : lap p z_true (-(Fu z_true + Fv h) - (σ_true * Aa) • Ua) := fun j => by
    have h1 : -(Fu dh j + Fv h j) = -μ p j * dh j := hlap_dh j
    have h2 : Aa * Ua j - Fu Ua j = -μ p j * Ua j := hlap_Ua j
    have hdh_eq : dh = σ_true • Ua + z_true := by dsimp only [z_true]; abel
    have hFu_eq : Fu dh = σ_true • Fu Ua + Fu z_true := by rw [hdh_eq, map_add, map_smul]
    change (-(Fu z_true + Fv h) - (σ_true * Aa) • Ua) j = -μ p j * (dh - σ_true • Ua) j
    have h3 : Fu dh j = σ_true * Fu Ua j + Fu z_true j := by
      have := congrArg (fun w : X => w j) hFu_eq
      rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at this
      exact this
    have h2' := congrArg (σ_true * ·) h2
    simp only [lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.neg_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [h1, h2', h3]
  have havg_eq : σ_true = -(avg (Fu z_true) + avg (Fv h)) / Aa := by
    have h0 := hlap_z 0
    rw [mu_zero, neg_zero, zero_mul] at h0
    simp only [lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.neg_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    have hUa0 : Ua 0 = 1 := hUa_avg
    rw [hUa0, mul_one] at h0
    change -(avg (Fu z_true) + avg (Fv h)) - σ_true * Aa = 0 at h0
    rw [eq_div_iff hAa_neg.ne]
    linarith only [h0]
  have hlap_z_tr : lap p z_true (-transOp p hL gp n a v (Fv h + Fu z_true)) := fun j => by
    have h1 := hlap_z j
    have htr : avg (Fv h + Fu z_true) = -(σ_true * Aa) := by
      change avgCLM (Fv h + Fu z_true) = _; rw [map_add]
      change avg (Fv h) + avg (Fu z_true) = _
      rw [havg_eq]; field_simp [hAa_neg.ne]; ring
    simp only [transOp, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
    rw [show avgCLM (Fv h + Fu z_true) = -(σ_true * Aa) from htr]
    have hUa_def : deriv (fun b => graphU p hL gp n b v) a = Ua := rfl
    rw [hUa_def]
    simp only [lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.neg_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    linarith only [h1]
  have hMfv_eq : mulXNeg1CLM p hL n (graphFv p hL gp n a v) (invQCLM p h) = invQCLM p (Fv h) := by
    have hs_u : safe p 0 u v := safe_graphU hL gp n ha_gp hv_gp
    exact (invQCLM_fderiv_F_v hL n hs_u hp).symm
  have hz_eq_sol : z_true = solveStableNeg1 hL gp n a v (invQCLM p (Fv h)) := by
    let A_op := -((negLapInv p hL).comp ((transOp p hL gp n a v).comp Fu))
    let rhs := -negLapInvNeg1 p hL (proj n (invQCLM p (Fv h))) +
      (inner ℝ (invQCLM p (Fv h)) (flat 1)) • negLapInv p hL Ua
    have hA : ‖A_op‖ ≤ 1 / 2 := by
      dsimp only [A_op]; rw [norm_neg]; exact norm_stableContr_le hL gp n ha_gp hv_gp
    have hFv_p : proj n (Fv h) = Fv h := by
      have hs_u : safe p 0 u v := safe_graphU hL gp n ha_gp hv_gp
      rw [show Fv h = fderiv ℝ (fun v' => F p n 0 u v') v h from rfl, fderiv_F_v_eq_mulX hL n hs_u, proj_idem]
    have hrhs_eq : rhs = negLapInv p hL (-transOp p hL gp n a v (Fv h)) := by
      have havg_Fv : inner ℝ (invQCLM p (Fv h)) (flat 1) = avg (Fv h) := by
        rw [← L2Inner_eq_inner_invQ, tsum_eq_single 0]
        · simp [coef, q_zero, flat_apply, avg]
        · intro j hj; simp [coef, flat_apply, hj]
      dsimp only [rhs]
      rw [← invQCLM_proj_comm, hFv_p, negLapInvNeg1_invQ, havg_Fv, ← map_neg, ← map_smul, ← map_add]
      congr 1; simp only [transOp, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]; abel
    have hfix_true : z_true = A_op z_true + rhs := by
      have hz_nl := eq_negLapInv_of_lap hL hz_avg hlap_z_tr
      conv_lhs => rw [hz_nl]
      rw [hrhs_eq]; dsimp only [A_op]
      rw [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← map_neg (negLapInv p hL), ← map_add (negLapInv p hL)]
      congr 1; rw [map_add]; abel
    have hA' : ‖-((negLapInv p hL).comp ((transOp p hL gp n a v).comp
        (fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v))))‖ ≤ 1 / 2 := hA
    dsimp only [solveStableNeg1]
    rw [dite_eq_left hA']
    exact linFix_unique hA' hfix_true
  have havg_inner : inner ℝ (flat 1) (invQCLM p (Fv h)) = avg (Fv h) := by
    rw [real_inner_comm, ← L2Inner_eq_inner_invQ, tsum_eq_single 0]
    · simp [coef, q_zero, flat_apply, avg]
    · intro j hj; simp [coef, flat_apply, hj]
  have hdu_eval : duNeg1 fc n v (invQCLM p h) = σ_true • Ua + z_true := by
    dsimp only [duNeg1]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      smul_apply, smul_eq_mul, innerSL_apply_apply, solveStableNeg1CLM_apply]
    rw [hMfv_eq, ← hz_eq_sol, havg_inner]
    change (-Aa⁻¹ * (avg (Fu z_true) + avg (Fv h))) • Ua + z_true = σ_true • Ua + z_true
    congr 2; rw [havg_eq]; ring
  rw [hdu_eval]; dsimp only [z_true]; abel

/-- Two-sided `O(√height)` bound on `-∂_a speed(low v, v)` along the attracting branch. -/
lemma speed_deriv_a_lower_bounds {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v : X} (hon : onLower p n (buildChart fc n) v) :
    let g := buildChart fc n
    let Aa := deriv (fun b => speed p n g b v) (g.low v)
    (5 / 12 : ℝ) * Real.sqrt (4 / 11) * Real.sqrt (g.height v) ≤ -Aa ∧
    -Aa ≤ (33 / 2 : ℝ) * Real.sqrt (12 / 5) * Real.sqrt (g.height v) := by
  intro g Aa
  have ha_Ac : |g.low v| < fc.A_c := hon.2.1
  have hvV : ‖v‖ < fc.V_c := hon.1.2.1
  have ha0 : |g.low v| < fc.fb.A₀ := by linarith [ha_Ac, fc.hA_eq, fc.fb.hA₀_pos]
  have hv0 : ‖v‖ < fc.fb.V₀ := by linarith [hvV, fc.hV_eq, fc.fb.hV₀_pos]
  have hvZ : ‖Q v‖ < fc.Z_c := hon.1.2.2
  have hsp_eq := speed_deriv_a_eq fc n ha_Ac hon.1 hon.2.2.1
  have hdv := fc.fb.hspeed_dv n g rfl (g.low v) v ha0 hv0
  have hdv_pos : 1 / 2 ≤ -fderiv ℝ (speed p n g (g.low v)) v (flat 1) := by linarith [hdv.2]
  have hdv_hi : -fderiv ℝ (speed p n g (g.low v)) v (flat 1) ≤ 3 / 2 := by linarith [hdv.1]
  have havg_eq : avg v = g.hgt (g.low v) (Q v) :=
    ((chartOK_buildChart fc n (B := ⟨0, 0, 0, 0⟩) (by simp [fc.hA_pos]) fc.hV_pos).2.2.2.2.2.2
      v hon.1 (g.low v) ha_Ac).2.1.mp hon.2.2.1
  have hht_eq : g.height v = g.hgt (g.low v) (Q v) - g.hgt (g.fold (Q v)) (Q v) := by
    change avg v - g.hgt (g.fold (Q v)) (Q v) = _; rw [havg_eq]
  have hq := chart_hgt_quad fc n ha_Ac.le hvZ
  have hgap_lo : Real.sqrt (4 / 11) * Real.sqrt (g.height v) ≤ g.fold (Q v) - g.low v := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 11)]
    exact (Real.sqrt_le_sqrt (by rw [hht_eq]; linarith [hq.2])).trans_eq (Real.sqrt_sq (sub_nonneg.mpr hon.2.2.2.1))
  have hgap_hi : g.fold (Q v) - g.low v ≤ Real.sqrt (12 / 5) * Real.sqrt (g.height v) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12 / 5)]
    exact (Real.sqrt_sq (sub_nonneg.mpr hon.2.2.2.1)).symm.trans_le
      (Real.sqrt_le_sqrt (by rw [hht_eq]; linarith [hq.1]))
  have hneg_da :
      (5 / 6 : ℝ) * (g.fold (Q v) - g.low v) ≤ -deriv (fun b => g.hgt b (Q v)) (g.low v) ∧
      -deriv (fun b => g.hgt b (Q v)) (g.low v) ≤ (11 / 2 : ℝ) * (g.fold (Q v) - g.low v) := by
    have hd_cd : ∀ b ∈ Icc (g.low v) (g.fold (Q v)),
        HasDerivAt (fun b' => deriv (fun c => g.hgt c (Q v)) b')
          (iteratedDeriv 2 (fun c => g.hgt c (Q v)) b) b := fun b hb => by
      have hb_0 : |b| < fc.fb.A₀ := abs_lt.mpr
        ⟨by linarith [(abs_lt.mp ha_Ac).1, hb.1, fc.hA_eq, fc.fb.hA₀_pos],
         by linarith [(abs_le.mp (chart_fold_abs_le fc n hvZ)).2, hb.2, fc.hA_eq, fc.fb.hA₀_pos]⟩
      have hcd : ContDiffAt ℝ 2 (fun c => g.hgt c (Q v)) b :=
        ((chart_hgt_contDiffAt fc n hb_0 hvZ).comp b
          (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num)
      have hcd_d : ContDiffAt ℝ 1 (deriv (fun c => g.hgt c (Q v))) b :=
        (hcd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
      exact (hcd_d.differentiableAt (by norm_num)).hasDerivAt
    have hd0 := chart_fold_d0 fc n hvZ
    have hlo_g := (convex_Icc (g.low v) (g.fold (Q v))).mul_sub_le_image_sub_of_le_deriv
      (fun b hb => (hd_cd b hb).continuousAt.continuousWithinAt)
      (fun b hb => (hd_cd b (interior_subset hb)).differentiableAt.differentiableWithinAt)
      (fun b hb => by
        have hb_m : b ∈ Icc (g.low v) (g.fold (Q v)) := interior_subset hb
        have hb_Ac : |b| < fc.A_c := abs_lt.mpr
          ⟨by linarith [(abs_lt.mp ha_Ac).1, hb_m.1],
           by linarith [(abs_le.mp (chart_fold_abs_le fc n hvZ)).2, hb_m.2, fc.hA_eq, fc.fb.hA₀_pos]⟩
        have h := (chart_hgt_d2 fc n hb_Ac hvZ).1
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero] at h
        exact h)
      (g.low v) (left_mem_Icc.mpr hon.2.2.2.1) (g.fold (Q v)) (right_mem_Icc.mpr hon.2.2.2.1) hon.2.2.2.1
    have hhi_g := (convex_Icc (g.low v) (g.fold (Q v))).image_sub_le_mul_sub_of_deriv_le
      (fun b hb => (hd_cd b hb).continuousAt.continuousWithinAt)
      (fun b hb => (hd_cd b (interior_subset hb)).differentiableAt.differentiableWithinAt)
      (fun b hb => by
        have hb_m : b ∈ Icc (g.low v) (g.fold (Q v)) := interior_subset hb
        have hb_Ac : |b| < fc.A_c := abs_lt.mpr
          ⟨by linarith [(abs_lt.mp ha_Ac).1, hb_m.1],
           by linarith [(abs_le.mp (chart_fold_abs_le fc n hvZ)).2, hb_m.2, fc.hA_eq, fc.fb.hA₀_pos]⟩
        have h := (chart_hgt_d2 fc n hb_Ac hvZ).2
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero] at h
        exact h)
      (g.low v) (left_mem_Icc.mpr hon.2.2.2.1) (g.fold (Q v)) (right_mem_Icc.mpr hon.2.2.2.1) hon.2.2.2.1
    change deriv (fun c => g.hgt c (Q v)) (g.fold (Q v)) = 0 at hd0
    rw [hd0, zero_sub] at hlo_g hhi_g
    exact ⟨by linarith, by linarith⟩
  have hAa_eq : -Aa = (-fderiv ℝ (speed p n g (g.low v)) v (flat 1)) * (-deriv (fun b => g.hgt b (Q v)) (g.low v)) := by
    change -deriv (fun b => speed p n g b v) (g.low v) = _; rw [hsp_eq]; ring
  rw [hAa_eq]
  have hgap_nn : 0 ≤ g.fold (Q v) - g.low v := sub_nonneg.mpr hon.2.2.2.1
  constructor
  · calc (5 / 12 : ℝ) * Real.sqrt (4 / 11) * Real.sqrt (g.height v)
        ≤ (1 / 2 : ℝ) * ((5 / 6 : ℝ) * (g.fold (Q v) - g.low v)) := by linarith [hgap_lo]
      _ ≤ (-fderiv ℝ (speed p n g (g.low v)) v (flat 1)) * (-deriv (fun b => g.hgt b (Q v)) (g.low v)) :=
          mul_le_mul hdv_pos hneg_da.1 (by positivity) (by linarith)
  · calc (-fderiv ℝ (speed p n g (g.low v)) v (flat 1)) * (-deriv (fun b => g.hgt b (Q v)) (g.low v))
        ≤ (3 / 2 : ℝ) * ((11 / 2 : ℝ) * (g.fold (Q v) - g.low v)) :=
          mul_le_mul hdv_hi hneg_da.2 (by linarith [hneg_da.1]) (by norm_num)
      _ ≤ (33 / 2 : ℝ) * Real.sqrt (12 / 5) * Real.sqrt (g.height v) := by
          have : 0 ≤ Real.sqrt (12 / 5 : ℝ) * Real.sqrt (g.height v) := by positivity
          linarith [hgap_hi]

lemma norm_duNeg1_le {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v : X} {M_fv : ℝ} (hon : onLower p n (buildChart fc n) v)
    (hh : 0 < (buildChart fc n).height v)
    (hM_fv : 0 ≤ M_fv)
    (hFv : ‖graphFv p fc.fb.hL fc.fb.gp n ((buildChart fc n).low v) v‖ ≤ M_fv) :
    let C_s := 2 * (1 + (9 / 4) * (μ p 1)⁻¹)
    let C_m := ‖mulXCLM p fc.fb.hL‖
    let c_A := (5 / 12 : ℝ) * Real.sqrt (4 / 11)
    ‖duNeg1 fc n v‖ ≤
      ((5 / 4 : ℝ) * ((fc.fb.gp.C₁ * fc.fb.gp.R_g * C_s + 1) * C_m * M_fv) / c_A +
        C_s * C_m * M_fv * Real.sqrt ((buildChart fc n).height v)) /
        Real.sqrt ((buildChart fc n).height v) := by
  intro C_s C_m c_A
  let hL := fc.fb.hL
  let gp := fc.fb.gp
  let g := buildChart fc n
  let a := g.low v
  let u := g.U a v
  let Ua := deriv (fun b => g.U b v) a
  let Aa := deriv (fun b => speed p n g b v) a
  have ha_Ac : |a| < fc.A_c := hon.2.1
  have ha0 : |a| < fc.fb.A₀ := by linarith [ha_Ac, fc.hA_eq, fc.fb.hA₀_pos]
  have ha_gp : |a| < gp.A_g := lt_of_lt_of_le ha0 fc.fb.hA₀_le
  have hvV : ‖v‖ < fc.V_c := hon.1.2.1
  have hv0 : ‖v‖ < fc.fb.V₀ := by linarith [hvV, fc.hV_eq, fc.fb.hV₀_pos]
  have hv_gp : ‖v‖ < gp.V_g := lt_of_lt_of_le hv0 fc.fb.hV₀_le
  have hv_R : ‖v‖ < gp.R_g := lt_of_lt_of_le hv_gp gp.hV_le_R
  have hsqrt_pos : 0 < Real.sqrt (g.height v) := Real.sqrt_pos.mpr hh
  have hcA_pos : 0 < c_A := by positivity
  have hAa_lo : c_A * Real.sqrt (g.height v) ≤ -Aa := (speed_deriv_a_lower_bounds fc n hon).1
  have hAa_pos : 0 < -Aa := lt_of_lt_of_le (mul_pos hcA_pos hsqrt_pos) hAa_lo
  have hUa_bd : ‖Ua‖ ≤ 5 / 4 := by
    have heq : (fun b => g.U b v) = fun b => graphU p hL gp n b v := funext fun b => rfl
    change ‖deriv (fun b => g.U b v) a‖ ≤ _; rw [heq]; exact norm_deriv_graphU_a_le hL gp n a hv_R
  have hFu_bd : ‖fderiv ℝ (fun u' => F p n 0 u' v) u‖ ≤ gp.C₁ * gp.R_g :=
    norm_fderiv_F_u_le_graph hL gp n ha_gp hv_gp
  have hS_bd : ‖solveStableNeg1CLM hL gp n a v‖ ≤ C_s := norm_solveStableNeg1CLM_le hL gp n ha_gp hv_gp
  have hMfv_bd : ‖mulXNeg1CLM p hL n (graphFv p hL gp n a v)‖ ≤ C_m * M_fv :=
    (norm_mulXNeg1CLM_le p hL n (graphFv p hL gp n a v)).trans
      (mul_le_mul_of_nonneg_left hFv (norm_nonneg (mulXCLM p hL)))
  have hC_s_pos : 0 < C_s := by have := mu_pos hL one_pos; positivity
  have hC_m_nn : 0 ≤ C_m := norm_nonneg (mulXCLM p hL)
  have hC₁_pos : 0 < gp.C₁ := gp.hC₁_pos
  have hR_pos : 0 < gp.R_g := gp.hR_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  dsimp only [duNeg1]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    smul_apply, smul_eq_mul, innerSL_apply_apply]
  set Mξ := mulXNeg1CLM p hL n (graphFv p hL gp n a v) ξ
  set z := solveStableNeg1CLM hL gp n a v Mξ
  have hMξ_bd : ‖Mξ‖ ≤ C_m * M_fv * ‖ξ‖ :=
    ((mulXNeg1CLM p hL n _).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right hMfv_bd (norm_nonneg ξ))
  have hz_bd : ‖z‖ ≤ C_s * C_m * M_fv * ‖ξ‖ := by
    calc ‖z‖ ≤ ‖solveStableNeg1CLM hL gp n a v‖ * ‖Mξ‖ := (solveStableNeg1CLM hL gp n a v).le_opNorm Mξ
      _ ≤ C_s * (C_m * M_fv * ‖ξ‖) := mul_le_mul hS_bd hMξ_bd (norm_nonneg _) hC_s_pos.le
      _ = C_s * C_m * M_fv * ‖ξ‖ := by ring
  have hσ_bd : |-Aa⁻¹ * (avg (fderiv ℝ (fun u' => F p n 0 u' v) u z) + inner ℝ (flat 1) Mξ)| ≤
      (gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv * ‖ξ‖ / (c_A * Real.sqrt (g.height v)) := by
    rw [abs_mul, show |-Aa⁻¹| = (-Aa)⁻¹ by rw [show -Aa⁻¹ = (-Aa)⁻¹ by ring, abs_of_pos (inv_pos.mpr hAa_pos)]]
    have hnum : |avg (fderiv ℝ (fun u' => F p n 0 u' v) u z) + inner ℝ (flat 1) Mξ| ≤
        (gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv * ‖ξ‖ := by
      have ha1 : |avg (fderiv ℝ (fun u' => F p n 0 u' v) u z)| ≤ gp.C₁ * gp.R_g * C_s * C_m * M_fv * ‖ξ‖ := by
        calc |avg (fderiv ℝ (fun u' => F p n 0 u' v) u z)|
            ≤ ‖fderiv ℝ (fun u' => F p n 0 u' v) u z‖ := lp.norm_apply_le_norm (by simp) _ 0
          _ ≤ ‖fderiv ℝ (fun u' => F p n 0 u' v) u‖ * ‖z‖ := (fderiv ℝ (fun u' => F p n 0 u' v) u).le_opNorm z
          _ ≤ (gp.C₁ * gp.R_g) * (C_s * C_m * M_fv * ‖ξ‖) :=
              mul_le_mul hFu_bd hz_bd (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have ha2 : |inner ℝ (flat 1) Mξ| ≤ C_m * M_fv * ‖ξ‖ := by
        calc |inner ℝ (flat 1) Mξ| ≤ ‖flat 1‖ * ‖Mξ‖ := abs_real_inner_le_norm _ _
          _ = ‖Mξ‖ := by rw [Spectral.norm_flat, abs_one, one_mul]
          _ ≤ C_m * M_fv * ‖ξ‖ := hMξ_bd
      exact (abs_add_le _ _).trans (by linarith)
    rw [div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ (mul_pos hcA_pos hsqrt_pos) hAa_lo) hnum (abs_nonneg _)
      (inv_nonneg.mpr (mul_pos hcA_pos hsqrt_pos).le)
  calc ‖(-Aa⁻¹ * (avg (fderiv ℝ (fun u' => F p n 0 u' v) u z) + inner ℝ (flat 1) Mξ)) • Ua + z‖
      ≤ |-Aa⁻¹ * (avg (fderiv ℝ (fun u' => F p n 0 u' v) u z) + inner ℝ (flat 1) Mξ)| * ‖Ua‖ + ‖z‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ ((gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv * ‖ξ‖ / (c_A * Real.sqrt (g.height v))) * (5 / 4) +
        C_s * C_m * M_fv * ‖ξ‖ :=
        add_le_add (mul_le_mul hσ_bd hUa_bd (norm_nonneg _) (by positivity)) hz_bd
    _ = ((5 / 4 : ℝ) * ((gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv) / c_A +
          C_s * C_m * M_fv * Real.sqrt (g.height v)) / Real.sqrt (g.height v) * ‖ξ‖ := by
        field_simp [hcA_pos.ne', hsqrt_pos.ne']

lemma norm_fderiv_lower_le_invQ {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v h : X} {M_fv : ℝ} (hon : onLower p n (buildChart fc n) v)
    (hh : 0 < (buildChart fc n).height v) (hp : proj n h = h)
    (hM_fv : 0 ≤ M_fv)
    (hFv : ‖graphFv p fc.fb.hL fc.fb.gp n ((buildChart fc n).low v) v‖ ≤ M_fv) :
    let C_s := 2 * (1 + (9 / 4) * (μ p 1)⁻¹)
    let C_m := ‖mulXCLM p fc.fb.hL‖
    let c_A := (5 / 12 : ℝ) * Real.sqrt (4 / 11)
    ‖fderiv ℝ (buildChart fc n).lower v h‖ ≤
      ((5 / 4 : ℝ) * ((fc.fb.gp.C₁ * fc.fb.gp.R_g * C_s + 1) * C_m * M_fv) / c_A +
        C_s * C_m * M_fv * Real.sqrt ((buildChart fc n).height v)) /
        Real.sqrt ((buildChart fc n).height v) * ‖invQCLM p h‖ := by
  rw [← duNeg1_invQ_eq_fderiv_lower fc n hon hh hp]
  exact ((duNeg1 fc n v).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_duNeg1_le fc n hon hh hM_fv hFv) (norm_nonneg _))

end FoldExit.Incoming
