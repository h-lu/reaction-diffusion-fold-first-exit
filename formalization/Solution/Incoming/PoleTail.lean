module

public import Solution.Incoming.PoleWeights

@[expose] public section

/-! # Integrating the pole-compensated source up to the inner interval -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {n : ℕ} {s t u T L M B R d : ℝ} {a q : X} {P f : ℝ → X}

lemma five_halves (hst : s ≤ t) (ht : t < T) :
    IntervalIntegrable (fun x => (T-x)^(-(5/2:ℝ))) volume s t ∧
    (∫ x in s..t, (T-x)^(-(5/2:ℝ))) ≤ (T-t)^(-(3/2:ℝ)) := by
  have hp : ∀ x ∈ Icc s t, 0 < T-x := fun _ hx => sub_pos.mpr (hx.2.trans_lt ht)
  have hc : ContinuousOn (fun x => T-x) (Icc s t) := by fun_prop
  have hi : IntervalIntegrable (fun x => (T-x)^(-(5/2:ℝ))) volume s t :=
    (hc.rpow_const (p := -(5/2:ℝ))
    (fun x hx => Or.inl (hp x hx).ne')).intervalIntegrable_of_Icc hst
  have he : (∫ x in s..t, (T-x)^(-(5/2:ℝ))) =
      2/3*(T-t)^(-(3/2:ℝ)) - 2/3*(T-s)^(-(3/2:ℝ)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => 2/3*(T-x)^(-(3/2:ℝ))) _ hi
    intro x hx
    rw [uIcc_of_le hst] at hx
    refine ((((hasDerivAt_id' x).const_sub T).rpow_const (p := -(3/2:ℝ))
      (Or.inl (hp x hx).ne')).const_mul (2/3)).congr_deriv ?_
    rw [show -(3/2:ℝ)-1 = -(5/2:ℝ) by norm_num]
    ring
  refine ⟨hi,?_⟩
  rw [he]
  linarith only [Real.rpow_nonneg (sub_pos.mpr ht).le (-(3/2:ℝ)),
    Real.rpow_nonneg (sub_pos.mpr (hst.trans_lt ht)).le (-(3/2:ℝ))]

def compensated (p : Model) (T : ℝ) (q : X) (f : ℝ → X) (t x : ℝ) :=
  heat p (t-x) (f x) + (T-x)⁻¹ • q

lemma compensated_bound (ht : t < T) {x : ℝ} (hx : x ≤ t)
    (hB : 0 ≤ B) (hq : ∀ r, 0 ≤ r → ‖heat p r q - q‖ ≤ Real.sqrt r * B)
    (hf : ‖f x + (T-x)⁻¹ • q‖ ≤ L * logWeight (T-x) / Real.sqrt (T-x) +
      R * (T-x)^(-(5/2:ℝ))) :
    ‖compensated p T q f t x‖ ≤ (L+B) * (logWeight (T-x) / Real.sqrt (T-x)) +
      R * (T-x)^(-(5/2:ℝ)) := by
  have h := sub_nonneg.mpr hx
  have hr := sub_pos.mpr (hx.trans_lt ht)
  have heq : compensated p T q f t x = heat p (t-x) (f x + (T-x)⁻¹ • q) -
      (T-x)⁻¹ • (heat p (t-x) q - q) := by
    simp only [compensated,← heatCLM_eq_heat p (t-x) h,map_add,map_smul,smul_sub]
    abel
  have h₁ : ‖(T-x)⁻¹ • (heat p (t-x) q - q)‖ ≤ B * (logWeight (T-x) / Real.sqrt (T-x)) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    refine (mul_le_mul_of_nonneg_left ((hq _ h).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (sub_le_sub_right ht.le x)) hB)) (inv_nonneg.mpr hr.le)).trans ?_
    have hs := Real.sqrt_pos.mpr hr
    calc
      _ = B * (1 / Real.sqrt (T-x)) := by field_simp; rw [Real.sq_sqrt hr.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (logWeight_one _) hs.le) hB
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_heat_le _ h _).trans hf) h₁).trans_eq (by ring))

def tailBound (L B R d r : ℝ) :=
  6 * (L+B) * Real.sqrt d * logWeight d + R * r^(-(3/2:ℝ))

lemma compensated_integral (hst : s ≤ t) (ht : t < T) (hs : T-s ≤ 1)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hq : ∀ r, 0 ≤ r → ‖heat p r q - q‖ ≤ Real.sqrt r * B)
    (hf : ∀ x ∈ Icc s t, ‖f x + (T-x)⁻¹ • q‖ ≤ L * logWeight (T-x) / Real.sqrt (T-x) +
      R * (T-x)^(-(5/2:ℝ))) :
    ‖∫ x in s..t, compensated p T q f t x‖ ≤ tailBound L B R (T-s) (T-t) := by
  obtain ⟨hi,h₁⟩ := log_weighted_half hst ht hs
  obtain ⟨hj,h₂⟩ := five_halves hst ht
  refine (intervalIntegral.norm_integral_le_of_norm_le hst (ae_of_all _ ?_)
    ((hi.const_mul (L+B)).add (hj.const_mul R))).trans ?_
  · intro x hx
    exact compensated_bound ht hx.2 hB hq (hf x (Ioc_subset_Icc_self hx))
  rw [intervalIntegral.integral_add (hi.const_mul (L+B)) (hj.const_mul R),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (add_nonneg hL hB))
    (mul_le_mul_of_nonneg_left h₂ hR)).trans_eq (by unfold tailBound; ring)

end FoldExit.Incoming
