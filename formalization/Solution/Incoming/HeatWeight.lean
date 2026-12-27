module

public import Solution.Incoming.SlowClock

public section

/-! # The integrable half-power weight of the heat kernel -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {n : ℕ} {s t T L M : ℝ} {a : X} {u f : ℝ → X}

lemma half_weight (hst : s ≤ t) (ht : t ≤ T) :
    IntervalIntegrable (fun x => (Real.sqrt (T-x))⁻¹) volume s t ∧
    (∫ x in s..t, (Real.sqrt (T-x))⁻¹) = 2 * (Real.sqrt (T-s) - Real.sqrt (T-t)) := by
  have he : ∀ x ∈ uIcc s t, (T-x)^(-(1/2:ℝ)) = (Real.sqrt (T-x))⁻¹ := by
    rw [uIcc_of_le hst]
    intro x hx
    rw [Real.rpow_neg (sub_nonneg.mpr (hx.2.trans ht)),Real.sqrt_eq_rpow]
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := T-t) (b := T-s)
    (r := -(1/2:ℝ)) (by norm_num)).comp_sub_left T
  rw [sub_sub_cancel,sub_sub_cancel] at hi
  refine ⟨hi.symm.congr fun x hx => he x (uIoc_subset_uIcc hx),?_⟩
  rw [← intervalIntegral.integral_congr he,
    intervalIntegral.integral_comp_sub_left (f := fun x => x^(-(1/2:ℝ))),
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2:ℝ))),
    show -(1/2:ℝ)+1 = 1/2 by norm_num,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  ring

lemma heat_half_weight (p : Model) (a : X) (ht : 0 < t) (ht' : t ≤ 1) :
    ‖heat p t a‖ ≤ (Real.sqrt t)⁻¹ * (2 * spatial p 0 a) := by
  have hn : 0 ≤ spatial p 0 a := by rw [← coefficients_norm]; exact norm_nonneg _
  have h₁ := inv_anti₀ (Real.sqrt_pos.mpr ht)
    (Real.sqrt_le_sqrt (show t ≤ 2*t by linarith))
  have h₂ := one_le_inv₀ (Real.sqrt_pos.mpr ht) |>.mpr (Real.sqrt_le_one.mpr ht')
  refine (norm_heat_le_spatial_zero ht a).trans ?_
  rw [← Real.sqrt_eq_rpow,Real.sqrt_inv]
  exact (mul_le_mul_of_nonneg_right (add_le_add h₂ h₁) hn).trans_eq (by ring)

lemma integrate_half_weight (hst : s ≤ t) (ht : t-s ≤ 1) (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc s t))
    (h : ∀ x ∈ Ioo s t, ‖f x‖ ≤ (Real.sqrt (t-x))⁻¹ * (2*M) + g x) :
    ‖∫ x in s..t, f x‖ ≤ 4*M + ∫ x in s..t, g x := by
  obtain ⟨hi,hval⟩ := half_weight hst (le_refl t)
  have hi' := hi.mul_const (2*M)
  have hg' : IntervalIntegrable g volume s t := hg.intervalIntegrable_of_Icc hst
  refine (intervalIntegral.norm_integral_le_of_norm_le hst ?_ (hi'.add hg')).trans ?_
  · filter_upwards [Measure.ae_ne volume t] with x hne
    intro hx
    exact h x ⟨hx.1,lt_of_le_of_ne hx.2 hne⟩
  rw [intervalIntegral.integral_add hi' hg',intervalIntegral.integral_mul_const,
    hval,sub_self,Real.sqrt_zero,sub_zero]
  have hle := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr ht) hM
  exact add_le_add (by linarith only [hle]) le_rfl

end FoldExit.Incoming
