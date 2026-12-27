module

public import Statement
public import Solution.Spectral.Scale
public import Solution.PDE.Mild
public import Solution.Geometry.BanachScale
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Lyapunov–Perron Linear Operators on Weighted Backward Histories

Implements the rank-uniform linear inverse operators for Lemma 3.1:
- `invLapQ p hL : X →L[ℝ] X`: `(-Δ)⁻¹ Q` on `X` with `‖invLapQ‖ ≤ (μ p 1)⁻¹`
- `lpOp p hL η hη0 hη1 : Hist X →L[ℝ] Hist (ℝ × X)`:
  - `.1 t = -∫ s in t..0, exp(η(t - s)) avg(f s)`
  - `.2 t = ∫ τ in Ici 0, exp(η τ) • heat p τ (Q (f (t - τ)))`
- `lpInit p hL η hη0 n : (ℝ × X) →L[ℝ] Hist (ℝ × X)`:
  - `.1 t = exp(η t) * (a - t * avg v)`
  - `.2 t = exp(η t) • (-invLapQ p hL (proj n v))`
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff BoundedContinuousFunction

namespace FoldExit.Geometry

open FoldExit.Spectral FoldExit.PDE

/-! ### 1. Inverse Laplacian on mean-zero modes -/

def invLapQ (p : Model) (hL : 0 < p.L) : X →L[ℝ] X :=
  diagCLM (fun j => if j = 0 then 0 else (μ p j)⁻¹) (μ p 1)⁻¹
    (inv_nonneg.mpr (mu_pos hL one_pos).le)
    fun j => by
      by_cases hj : j = 0
      · simp [hj, inv_nonneg.mpr (mu_pos hL one_pos).le]
      · simp only [hj, ↓reduceIte, abs_of_nonneg (inv_nonneg.mpr (mu_nonneg p j))]
        exact inv_anti₀ (mu_pos hL one_pos) (mu_one_le (Nat.pos_of_ne_zero hj))

theorem invLapQ_apply {p : Model} (hL : 0 < p.L) (u : X) (j : ℕ) :
    invLapQ p hL u j = (if j = 0 then 0 else (μ p j)⁻¹) * u j := by
  exact diagCLM_apply _ _ _ _ u j

theorem norm_invLapQ_le {p : Model} (hL : 0 < p.L) :
    ‖invLapQ p hL‖ ≤ (μ p 1)⁻¹ :=
  norm_diagCLM_le _ _ _ _

theorem avg_invLapQ {p : Model} (hL : 0 < p.L) (u : X) : avg (invLapQ p hL u) = 0 := by
  simp [avg, invLapQ_apply]

theorem proj_invLapQ_comm {p : Model} (hL : 0 < p.L) (n : ℕ) (u : X) :
    proj n (invLapQ p hL u) = invLapQ p hL (proj n u) := by
  ext j; simp only [proj_apply, invLapQ_apply]; split_ifs <;> ring

theorem invLapQ_Q {p : Model} (hL : 0 < p.L) (u : X) :
    invLapQ p hL (Q u) = invLapQ p hL u := by
  ext j; simp only [invLapQ_apply, Q_apply]; split_ifs <;> simp

theorem lap_invLapQ {p : Model} (hL : 0 < p.L) (u : X) :
    lap p (invLapQ p hL u) (-Q u) := by
  intro j
  simp only [lp.coeFn_neg, Pi.neg_apply, Q_apply, invLapQ_apply]
  by_cases hj : j = 0
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    have hμ : μ p j ≠ 0 := (mu_pos hL (Nat.pos_of_ne_zero hj)).ne'
    field_simp [hμ]

theorem eq_invLapQ_of_lap {p : Model} (hL : 0 < p.L) {u d : X}
    (havg : avg u = 0) (hlap : lap p u d) : u = -invLapQ p hL d := by
  ext j
  simp only [lp.coeFn_neg, Pi.neg_apply, invLapQ_apply]
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte, zero_mul, neg_zero]; exact havg
  · simp only [hj, ↓reduceIte]
    have hμ : μ p j ≠ 0 := (mu_pos hL (Nat.pos_of_ne_zero hj)).ne'
    have h := hlap j
    rw [h]; field_simp [hμ]

/-! ### 2. Backward clamping helper and `exp` integrals -/

def clampNeg (t : ℝ) : Iic (0 : ℝ) := ⟨min t 0, mem_Iic.mpr (min_le_right _ _)⟩

theorem clampNeg_val_of_nonpos {t : ℝ} (ht : t ≤ 0) : (clampNeg t).val = t :=
  min_eq_left ht

theorem continuous_clampNeg : Continuous clampNeg :=
  (continuous_id.min continuous_const).subtype_mk fun x => mem_Iic.mpr (min_le_right x 0)

private lemma integrableOn_exp_neg_Ici {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun τ : ℝ => Real.exp (-c * τ)) (Ici 0) := by
  have := integrableOn_exp_mul_Ioi (a := -c) (by linarith : -c < 0) 0
  exact this.congr_set_ae Ioi_ae_eq_Ici.symm

private lemma integral_exp_neg_Ici {c : ℝ} (hc : 0 < c) :
    ∫ τ in Ici (0 : ℝ), Real.exp (-c * τ) = c⁻¹ := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (a := -c) (by linarith : -c < 0) 0]
  simp

private lemma hist_eval_sub (f : Hist X) (t : Iic (0 : ℝ)) {τ : ℝ} (hτ : 0 ≤ τ) :
    clampNeg (t.val - τ) = ⟨t.val - τ, mem_Iic.mpr (by have : t.val ≤ 0 := t.property; linarith)⟩ := by
  ext; exact min_eq_left (by have : t.val ≤ 0 := t.property; linarith)

/-! ### 3. Lyapunov–Perron operator `lpOp` -/

private lemma lpOp_kernel_bound {p : Model} {η : ℝ} (hη1 : η < μ p 1)
    (f : Hist X) (t : Iic (0 : ℝ)) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖Real.exp (η * τ) • heat p τ (Q (f (clampNeg (t.val - τ))))‖ ≤
      Real.exp (-(μ p 1 - η) * τ) * ‖f‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (η * τ) * ‖heat p τ (Q (f (clampNeg (t.val - τ))))‖
      ≤ Real.exp (η * τ) * (Real.exp (-μ p 1 * τ) * ‖Q (f (clampNeg (t.val - τ)))‖) :=
        mul_le_mul_of_nonneg_left (norm_heat_Q_le p hτ _) (Real.exp_pos _).le
    _ = Real.exp (-(μ p 1 - η) * τ) * ‖Q (f (clampNeg (t.val - τ)))‖ := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (-(μ p 1 - η) * τ) * ‖f‖ :=
        mul_le_mul_of_nonneg_left ((norm_Q_le _).trans (BoundedContinuousFunction.norm_coe_le_norm f _))
          (Real.exp_pos _).le

private lemma lpOp_kernel_cont {p : Model} (f : Hist X) (η : ℝ) (t : Iic (0 : ℝ)) :
    ContinuousOn (fun τ : ℝ => Real.exp (η * τ) • heat p τ (Q (f (clampNeg (t.val - τ))))) (Ici 0) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
    (continuousOn_heat_apply_pair p continuousOn_id (fun _ hτ => hτ)
      ((QCLM.continuous.comp (f.continuous.comp (continuous_clampNeg.comp (continuous_const.sub continuous_id)))).congr
        fun τ => QCLM_eq_Q _).continuousOn)

lemma lpOp_kernel_integrable {p : Model} {η : ℝ} (hη1 : η < μ p 1)
    (f : Hist X) (t : Iic (0 : ℝ)) :
    IntegrableOn (fun τ : ℝ => Real.exp (η * τ) • heat p τ (Q (f (clampNeg (t.val - τ))))) (Ici 0) := by
  have hc : 0 < μ p 1 - η := sub_pos.mpr hη1
  refine ((integrableOn_exp_neg_Ici hc).mul_const ‖f‖).mono'
    ((lpOp_kernel_cont f η t).aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  exact lpOp_kernel_bound hη1 f t hτ

def lpOpFun1 (η : ℝ) (f : Hist X) (t : Iic (0 : ℝ)) : ℝ :=
  -∫ s in t.val..(0 : ℝ), Real.exp (η * (t.val - s)) * avg (f (clampNeg s))

def lpOpFun2 (p : Model) (η : ℝ) (f : Hist X) (t : Iic (0 : ℝ)) : X :=
  ∫ τ in Ici (0 : ℝ), Real.exp (η * τ) • heat p τ (Q (f (clampNeg (t.val - τ))))

lemma lpOpFun1_bound {η : ℝ} (hη0 : 0 < η) (f : Hist X) (t : Iic (0 : ℝ)) :
    |lpOpFun1 η f t| ≤ η⁻¹ * ‖f‖ := by
  rw [lpOpFun1, abs_neg]
  have hle : t.val ≤ 0 := t.property
  calc |∫ s in t.val..(0 : ℝ), Real.exp (η * (t.val - s)) * avg (f (clampNeg s))|
      ≤ ∫ s in t.val..(0 : ℝ), Real.exp (η * (t.val - s)) * ‖f‖ := by
        refine intervalIntegral.abs_integral_le_integral_abs hle |>.trans ?_
        refine intervalIntegral.integral_mono_on hle ?_ ?_ fun s _ => ?_
        · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
            (avgCLM.continuous.comp (f.continuous.comp continuous_clampNeg))).abs.intervalIntegrable _ _
        · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
            continuous_const).intervalIntegrable _ _
        · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left
            ((show |avg (f (clampNeg s))| ≤ ‖f (clampNeg s)‖ from lp.norm_apply_le_norm (by simp) _ _).trans
              (BoundedContinuousFunction.norm_coe_le_norm f _))
            (Real.exp_pos _).le
    _ = (∫ s in t.val..(0 : ℝ), Real.exp (η * (t.val - s))) * ‖f‖ :=
        intervalIntegral.integral_mul_const _ _
    _ = (1 - Real.exp (η * t.val)) / η * ‖f‖ := by
        congr 1
        have hd : ∀ s ∈ uIcc t.val 0,
            HasDerivAt (fun x : ℝ => -Real.exp (η * (t.val - x)) / η) (Real.exp (η * (t.val - s))) s :=
          fun s _ => by
            have h1 := ((hasDerivAt_const s t.val).sub (hasDerivAt_id s)).const_mul η
            have h2 := (h1.exp.neg).div_const η
            refine h2.congr_deriv ?_
            have : -(Real.exp (η * (t.val - s)) * (η * (0 - 1))) / η = Real.exp (η * (t.val - s)) := by
              field_simp [hη0.ne']; ring
            exact this
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
        simp [sub_zero, sub_self]; ring
    _ ≤ η⁻¹ * ‖f‖ := by
        gcongr; rw [div_le_iff₀ hη0]
        calc 1 - Real.exp (η * t.val) ≤ 1 := by linarith [Real.exp_pos (η * t.val)]
          _ = η⁻¹ * η := by field_simp [hη0.ne']

lemma lpOpFun2_bound {p : Model} {η : ℝ} (hη1 : η < μ p 1) (f : Hist X) (t : Iic (0 : ℝ)) :
    ‖lpOpFun2 p η f t‖ ≤ (μ p 1 - η)⁻¹ * ‖f‖ := by
  have hc : 0 < μ p 1 - η := sub_pos.mpr hη1
  calc ‖∫ τ in Ici (0 : ℝ), Real.exp (η * τ) • heat p τ (Q (f (clampNeg (t.val - τ))))‖
      ≤ ∫ τ in Ici (0 : ℝ), Real.exp (-(μ p 1 - η) * τ) * ‖f‖ :=
        norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ici hc).mul_const ‖f‖)
          ((ae_restrict_mem measurableSet_Ici).mono fun τ hτ => lpOp_kernel_bound hη1 f t hτ)
    _ = (∫ τ in Ici (0 : ℝ), Real.exp (-(μ p 1 - η) * τ)) * ‖f‖ :=
        MeasureTheory.integral_mul_const _ _
    _ = (μ p 1 - η)⁻¹ * ‖f‖ := by rw [integral_exp_neg_Ici hc]

lemma continuous_lpOpFun1 (η : ℝ) (f : Hist X) : Continuous (lpOpFun1 η f) := by
  have hc_int : Continuous (fun s : ℝ => Real.exp (-η * s) * avg (f (clampNeg s))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (avgCLM.continuous.comp (f.continuous.comp continuous_clampNeg))
  have hF_c : Continuous (fun x : ℝ => ∫ s in (0 : ℝ)..x, Real.exp (-η * s) * avg (f (clampNeg s))) :=
    intervalIntegral.continuous_primitive (μ := volume) (f := fun s : ℝ => Real.exp (-η * s) * avg (f (clampNeg s)))
      (fun a b => hc_int.intervalIntegrable a b) 0
  have heq' : lpOpFun1 η f = fun t : Iic (0 : ℝ) =>
      Real.exp (η * t.val) * ∫ s in (0 : ℝ)..t.val, Real.exp (-η * s) * avg (f (clampNeg s)) := by
    funext t; unfold lpOpFun1
    rw [intervalIntegral.integral_symm 0 t.val, neg_neg]
    calc ∫ s in (0 : ℝ)..t.val, Real.exp (η * (t.val - s)) * avg (f (clampNeg s))
        = ∫ s in (0 : ℝ)..t.val, Real.exp (η * t.val) * (Real.exp (-η * s) * avg (f (clampNeg s))) := by
          refine intervalIntegral.integral_congr fun s _ => ?_
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ = Real.exp (η * t.val) * ∫ s in (0 : ℝ)..t.val, Real.exp (-η * s) * avg (f (clampNeg s)) :=
          intervalIntegral.integral_const_mul _ _
  rw [heq']
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
    (hF_c.comp continuous_subtype_val)

lemma continuous_lpOpFun2 {p : Model} {η : ℝ} (hη1 : η < μ p 1) (f : Hist X) :
    Continuous (lpOpFun2 p η f) := by
  have hc : 0 < μ p 1 - η := sub_pos.mpr hη1
  refine continuous_of_dominated (bound := fun τ => Real.exp (-(μ p 1 - η) * τ) * ‖f‖)
    (fun t => ((lpOp_kernel_cont f η t).aestronglyMeasurable measurableSet_Ici))
    (fun t => (ae_restrict_mem measurableSet_Ici).mono fun τ hτ => lpOp_kernel_bound hη1 f t hτ)
    ((integrableOn_exp_neg_Ici hc).mul_const ‖f‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  have hQ_c : Continuous (fun t : Iic (0 : ℝ) => Q (f (clampNeg (t.val - τ)))) := by
    have h1 : Continuous (fun t : Iic (0 : ℝ) => t.val - τ) := continuous_subtype_val.sub continuous_const
    have h2 : Continuous (fun t : Iic (0 : ℝ) => clampNeg (t.val - τ)) := continuous_clampNeg.comp h1
    exact (QCLM.continuous.comp (f.continuous.comp h2)).congr fun t => QCLM_eq_Q _
  exact (continuous_const (y := Real.exp (η * τ))).smul ((heatCLM p τ (mem_Ici.mp hτ)).continuous.comp hQ_c)

def lpOp (p : Model) (hL : 0 < p.L) (η : ℝ) (hη0 : 0 < η) (hη1 : η < μ p 1) :
    Hist X →L[ℝ] Hist (ℝ × X) :=
  LinearMap.mkContinuous
    { toFun := fun (f : Hist X) =>
        histMk (fun t => (lpOpFun1 η f t, lpOpFun2 p η f t))
          ((continuous_lpOpFun1 η f).prodMk (continuous_lpOpFun2 hη1 f))
          (max η⁻¹ (μ p 1 - η)⁻¹ * ‖f‖) (by
            have _ := mu_pos hL one_pos
            have : 0 ≤ max η⁻¹ (μ p 1 - η)⁻¹ := le_max_of_le_left (inv_nonneg.mpr hη0.le)
            positivity)
          fun t => by
            rw [Prod.norm_def]
            exact max_le
              ((lpOpFun1_bound hη0 f t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)))
              ((lpOpFun2_bound hη1 f t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg f)))
      map_add' := fun (f₁ f₂ : Hist X) => by
        refine BoundedContinuousFunction.ext fun t => Prod.ext ?_ ?_
        · change lpOpFun1 η (f₁ + f₂) t = lpOpFun1 η f₁ t + lpOpFun1 η f₂ t
          unfold lpOpFun1
          have hi : ∀ f : Hist X, IntervalIntegrable
              (fun s => Real.exp (η * (t.val - s)) * avg (f (clampNeg s))) volume t.val 0 := fun f =>
            ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
              (avgCLM.continuous.comp (f.continuous.comp continuous_clampNeg))).intervalIntegrable _ _
          have hadd := intervalIntegral.integral_add (hi f₁) (hi f₂)
          have hfun : (fun s => Real.exp (η * (t.val - s)) * avg ((f₁ + f₂) (clampNeg s))) =
              fun s => Real.exp (η * (t.val - s)) * avg (f₁ (clampNeg s)) +
                Real.exp (η * (t.val - s)) * avg (f₂ (clampNeg s)) := by
            funext s
            change Real.exp (η * (t.val - s)) * avgCLM (f₁ (clampNeg s) + f₂ (clampNeg s)) = _
            rw [map_add avgCLM]; change _ * (avg _ + avg _) = _; ring
          rw [hfun, hadd]; ring
        · change lpOpFun2 p η (f₁ + f₂) t = lpOpFun2 p η f₁ t + lpOpFun2 p η f₂ t
          unfold lpOpFun2
          rw [← integral_add (lpOp_kernel_integrable hη1 f₁ t) (lpOp_kernel_integrable hη1 f₂ t)]
          exact MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun τ hτ => by
            change Real.exp _ • heat p τ (Q (f₁ _ + f₂ _)) =
              Real.exp _ • heat p τ (Q (f₁ _)) + Real.exp _ • heat p τ (Q (f₂ _))
            rw [← QCLM_eq_Q, ← QCLM_eq_Q, ← QCLM_eq_Q,
              ← heatCLM_eq_heat p τ hτ, ← heatCLM_eq_heat p τ hτ, ← heatCLM_eq_heat p τ hτ,
              map_add, map_add, smul_add]
      map_smul' := fun r (f : Hist X) => by
        refine BoundedContinuousFunction.ext fun t => Prod.ext ?_ ?_
        · change lpOpFun1 η (r • f) t = r * lpOpFun1 η f t
          unfold lpOpFun1
          have hfun : (fun s => Real.exp (η * (t.val - s)) * avg ((r • f) (clampNeg s))) =
              fun s => r * (Real.exp (η * (t.val - s)) * avg (f (clampNeg s))) := by
            funext s
            change Real.exp (η * (t.val - s)) * avgCLM (r • f (clampNeg s)) = _
            rw [map_smul avgCLM]; change _ * (r * avg _) = _; ring
          rw [hfun, intervalIntegral.integral_const_mul]; ring
        · change lpOpFun2 p η (r • f) t = r • lpOpFun2 p η f t
          unfold lpOpFun2
          rw [← integral_smul]
          exact MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun τ hτ => by
            change Real.exp _ • heat p τ (Q (r • f _)) = r • (Real.exp _ • heat p τ (Q (f _)))
            rw [← QCLM_eq_Q, ← QCLM_eq_Q, ← heatCLM_eq_heat p τ hτ, ← heatCLM_eq_heat p τ hτ,
              map_smul, map_smul, smul_comm] }
    (max η⁻¹ (μ p 1 - η)⁻¹) fun (f : Hist X) => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact norm_histMk_le _ _ _ _ _

theorem lpOp_apply_fst {p : Model} (hL : 0 < p.L) {η : ℝ} (hη0 : 0 < η) (hη1 : η < μ p 1)
    (f : Hist X) (t : Iic (0 : ℝ)) :
    (lpOp p hL η hη0 hη1 f t).1 = lpOpFun1 η f t := rfl

theorem lpOp_apply_snd {p : Model} (hL : 0 < p.L) {η : ℝ} (hη0 : 0 < η) (hη1 : η < μ p 1)
    (f : Hist X) (t : Iic (0 : ℝ)) :
    (lpOp p hL η hη0 hη1 f t).2 = lpOpFun2 p η f t := rfl

theorem norm_lpOp_le {p : Model} (hL : 0 < p.L) {η : ℝ} (hη0 : 0 < η) (hη1 : η < μ p 1) :
    ‖lpOp p hL η hη0 hη1‖ ≤ max η⁻¹ (μ p 1 - η)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (le_max_of_le_left (inv_nonneg.mpr hη0.le)) _

theorem lpOp_compat {p : Model} (hL : 0 < p.L) {α β : ℝ} (h : α ≤ β)
    (hα0 : 0 < α) (hα1 : α < μ p 1) (hβ0 : 0 < β) (hβ1 : β < μ p 1) :
    (histEmbed (ℝ × X) h).comp (lpOp p hL α hα0 hα1) =
      (lpOp p hL β hβ0 hβ1).comp (histEmbed X h) := by
  refine ContinuousLinearMap.ext fun f => BoundedContinuousFunction.ext fun t => Prod.ext ?_ ?_
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, histEmbed_apply,
      Prod.smul_fst, smul_eq_mul, lpOp_apply_fst, lpOp_apply_fst]
    unfold lpOpFun1
    rw [mul_neg]
    congr 1
    calc Real.exp ((β - α) * t.val) * ∫ s in t.val..(0 : ℝ), Real.exp (α * (t.val - s)) * avg (f (clampNeg s))
        = ∫ s in t.val..(0 : ℝ), Real.exp ((β - α) * t.val) * (Real.exp (α * (t.val - s)) * avg (f (clampNeg s))) :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ = ∫ s in t.val..(0 : ℝ), Real.exp (β * (t.val - s)) * avg (histEmbed X h f (clampNeg s)) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le t.property] at hs
          rw [histEmbed_apply, clampNeg_val_of_nonpos hs.2]
          have hsm : avg (Real.exp ((β - α) * s) • f (clampNeg s)) =
              Real.exp ((β - α) * s) * avg (f (clampNeg s)) := by simp [avg]
          rw [hsm, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, histEmbed_apply,
      Prod.smul_snd, lpOp_apply_snd, lpOp_apply_snd]
    unfold lpOpFun2
    rw [← integral_smul]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun τ hτ => by
      have hts : (clampNeg (t.val - τ)).val = t.val - τ :=
        clampNeg_val_of_nonpos (by have : t.val ≤ 0 := t.property; linarith [mem_Ici.mp hτ])
      change Real.exp ((β - α) * t.val) • (Real.exp (α * τ) • heat p τ (Q (f _))) =
        Real.exp (β * τ) • heat p τ (Q (Real.exp ((β - α) * (clampNeg (t.val - τ)).val) • f _))
      rw [hts, ← QCLM_eq_Q, ← QCLM_eq_Q, ← heatCLM_eq_heat p τ hτ, ← heatCLM_eq_heat p τ hτ,
        map_smul, map_smul, smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring

theorem avg_lpOp_snd {p : Model} (hL : 0 < p.L) {η : ℝ} (hη0 : 0 < η) (hη1 : η < μ p 1)
    (f : Hist X) (t : Iic (0 : ℝ)) : avg (lpOp p hL η hη0 hη1 f t).2 = 0 := by
  rw [lpOp_apply_snd, lpOpFun2]
  change avgCLM (∫ τ in Ici (0 : ℝ), Real.exp (η * τ) • heat p τ (Q (f (clampNeg (t.val - τ))))) = 0
  rw [← ContinuousLinearMap.integral_comp_comm avgCLM (lpOp_kernel_integrable hη1 f t)]
  refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun τ hτ => ?_).trans
    (MeasureTheory.integral_zero ℝ ℝ)
  change avg (Real.exp (η * τ) • heat p τ (Q (f _))) = 0
  simp only [avg, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, heat_apply p τ hτ, Q_apply,
    ↓reduceIte, mul_zero]

theorem proj_lpOp_snd {p : Model} (hL : 0 < p.L) {η : ℝ} (hη0 : 0 < η) (hη1 : η < μ p 1)
    (n : ℕ) {f : Hist X} (hf : ∀ t, proj n (f t) = f t) (t : Iic (0 : ℝ)) :
    proj n (lpOp p hL η hη0 hη1 f t).2 = (lpOp p hL η hη0 hη1 f t).2 := by
  rw [← projCLM_eq_proj n, lpOp_apply_snd, lpOpFun2,
    ← ContinuousLinearMap.integral_comp_comm (projCLM n) (lpOp_kernel_integrable hη1 f t)]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun τ hτ => by
    rw [map_smul, projCLM_eq_proj, ← heat_proj_comm p n hτ, proj_Q_comm, hf]

/-! ### 4. Homogeneous initial term `lpInit` -/

lemma abs_mul_exp_le {η : ℝ} (hη0 : 0 < η) {t : ℝ} (ht : t ≤ 0) :
    |t| * Real.exp (η * t) ≤ η⁻¹ := by
  have hx : 0 ≤ η * (-t) := mul_nonneg hη0.le (neg_nonneg.mpr ht)
  have h1 : η * (-t) ≤ Real.exp (η * (-t)) := le_trans (by linarith) (Real.add_one_le_exp _)
  rw [abs_of_nonpos ht]
  calc -t * Real.exp (η * t) = η⁻¹ * (η * (-t) * Real.exp (-(η * (-t)))) := by
        rw [show -(η * (-t)) = η * t by ring]; field_simp [hη0.ne']
    _ ≤ η⁻¹ * 1 := mul_le_mul_of_nonneg_left
        (by rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact h1)
        (inv_nonneg.mpr hη0.le)
    _ = η⁻¹ := mul_one _

def lpInit (p : Model) (hL : 0 < p.L) (η : ℝ) (hη0 : 0 < η) (n : ℕ) :
    (ℝ × X) →L[ℝ] Hist (ℝ × X) :=
  LinearMap.mkContinuous
    { toFun := fun (q : ℝ × X) =>
        histMk (fun t => (Real.exp (η * t.val) * (q.1 - t.val * avg q.2),
            Real.exp (η * t.val) • (-invLapQ p hL (proj n q.2))))
          (((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
            (continuous_const.sub (continuous_subtype_val.mul continuous_const))).prodMk
            ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul continuous_const))
          (max (1 + η⁻¹) (μ p 1)⁻¹ * ‖q‖) (by have _ := mu_pos hL one_pos; positivity)
          fun t => by
            have he : Real.exp (η * t.val) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hη0.le t.property)
            rw [Prod.norm_def]
            refine max_le ?_ ?_
            · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have ha1 : |q.1| ≤ ‖q‖ := le_max_left _ _
              have ha2 : |avg q.2| ≤ ‖q‖ :=
                (lp.norm_apply_le_norm (by simp) q.2 0).trans (le_max_right _ _)
              calc Real.exp (η * t.val) * |q.1 - t.val * avg q.2|
                  ≤ Real.exp (η * t.val) * (|q.1| + |t.val| * |avg q.2|) :=
                    mul_le_mul_of_nonneg_left (by simpa [abs_mul] using abs_sub q.1 (t.val * avg q.2))
                      (Real.exp_pos _).le
                _ = Real.exp (η * t.val) * |q.1| + (|t.val| * Real.exp (η * t.val)) * |avg q.2| := by ring
                _ ≤ 1 * ‖q‖ + η⁻¹ * ‖q‖ := add_le_add (mul_le_mul he ha1 (abs_nonneg _) zero_le_one)
                    (mul_le_mul (abs_mul_exp_le hη0 t.property) ha2 (abs_nonneg _) (inv_nonneg.mpr hη0.le))
                _ = (1 + η⁻¹) * ‖q‖ := by ring
                _ ≤ max (1 + η⁻¹) (μ p 1)⁻¹ * ‖q‖ :=
                    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg q)
            · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_neg]
              calc Real.exp (η * t.val) * ‖invLapQ p hL (proj n q.2)‖
                  ≤ 1 * ((μ p 1)⁻¹ * ‖proj n q.2‖) := mul_le_mul he
                    (((invLapQ p hL).le_opNorm _).trans
                      (mul_le_mul_of_nonneg_right (norm_invLapQ_le hL) (norm_nonneg _)))
                    (norm_nonneg _) zero_le_one
                _ ≤ (μ p 1)⁻¹ * ‖q‖ := by
                    rw [one_mul]; exact mul_le_mul_of_nonneg_left
                      ((norm_proj_le n q.2).trans (le_max_right _ _)) (inv_nonneg.mpr (mu_pos hL one_pos).le)
                _ ≤ max (1 + η⁻¹) (μ p 1)⁻¹ * ‖q‖ :=
                    mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg q)
      map_add' := fun (q₁ q₂ : ℝ × X) => by
        refine BoundedContinuousFunction.ext fun t => Prod.ext ?_ ?_
        · simp only [histMk_apply, FunLike.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]
          rw [show avg (q₁.2 + q₂.2) = avg q₁.2 + avg q₂.2 from map_add avgCLM _ _]; ring
        · simp only [histMk_apply, FunLike.coe_add, Pi.add_apply, Prod.snd_add]
          rw [← projCLM_eq_proj n, ← projCLM_eq_proj n, ← projCLM_eq_proj n, map_add, map_add, neg_add, smul_add]
      map_smul' := fun r (q : ℝ × X) => by
        refine BoundedContinuousFunction.ext fun t => Prod.ext ?_ ?_
        · simp only [histMk_apply, FunLike.coe_smul, Pi.smul_apply,
            Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
          rw [show avg (r • q.2) = r * avg q.2 from map_smul avgCLM r q.2]; ring
        · simp only [histMk_apply, FunLike.coe_smul, Pi.smul_apply,
            Prod.smul_snd, RingHom.id_apply]
          rw [← projCLM_eq_proj n, ← projCLM_eq_proj n, map_smul, map_smul, smul_neg,
            smul_comm (Real.exp (η * t.val)) r, smul_neg, smul_neg] }
    (max (1 + η⁻¹) (μ p 1)⁻¹) fun (q : ℝ × X) => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact norm_histMk_le _ _ _ _ _

theorem lpInit_apply {p : Model} (hL : 0 < p.L) {η : ℝ} (hη0 : 0 < η) (n : ℕ)
    (q : ℝ × X) (t : Iic (0 : ℝ)) :
    lpInit p hL η hη0 n q t =
      (Real.exp (η * t.val) * (q.1 - t.val * avg q.2),
       Real.exp (η * t.val) • (-invLapQ p hL (proj n q.2))) := rfl

theorem lpInit_compat {p : Model} (hL : 0 < p.L) {α β : ℝ} (h : α ≤ β)
    (hα0 : 0 < α) (hβ0 : 0 < β) (n : ℕ) (q : ℝ × X) :
    histEmbed (ℝ × X) h (lpInit p hL α hα0 n q) = lpInit p hL β hβ0 n q := by
  refine BoundedContinuousFunction.ext fun t => Prod.ext ?_ ?_
  · rw [histEmbed_apply, Prod.smul_fst, smul_eq_mul, lpInit_apply, lpInit_apply]
    dsimp only; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  · rw [histEmbed_apply, Prod.smul_snd, lpInit_apply, lpInit_apply]
    dsimp only; rw [smul_smul, ← Real.exp_add]; congr 2; ring

theorem avg_lpInit_snd {p : Model} (hL : 0 < p.L) {η : ℝ} (hη0 : 0 < η) (n : ℕ)
    (q : ℝ × X) (t : Iic (0 : ℝ)) : avg (lpInit p hL η hη0 n q t).2 = 0 := by
  rw [lpInit_apply]; dsimp only
  simp only [avg, lp.coeFn_smul, lp.coeFn_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
    invLapQ_apply, ↓reduceIte, zero_mul, neg_zero, mul_zero]

theorem proj_lpInit_snd {p : Model} (hL : 0 < p.L) {η : ℝ} (hη0 : 0 < η) (n : ℕ)
    (q : ℝ × X) (t : Iic (0 : ℝ)) : proj n (lpInit p hL η hη0 n q t).2 = (lpInit p hL η hη0 n q t).2 := by
  rw [lpInit_apply]; dsimp only
  rw [← projCLM_eq_proj n, map_smul, map_neg, projCLM_eq_proj, proj_invLapQ_comm, proj_idem]

end FoldExit.Geometry
