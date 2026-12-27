module

public import Solution.Incoming.CompensatedStep

public section

/-! # Time variation of the integral accumulated before the cutoff -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {n : ℕ} {s t u T L M B R d : ℝ} {a q : X} {P f : ℝ → X}

lemma change_kernel (ht : t ≤ u) (hu : u < T)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hs : T-s ≤ 1)
    (hq : ∀ r, 0 ≤ r → ‖heat p r q - q‖ ≤ Real.sqrt r * B)
    {x : ℝ} (hx : x ∈ Icc s t)
    (hf : ‖f x + (T-x)⁻¹ • q‖ ≤ L * logWeight (T-x) / Real.sqrt (T-x)) :
    ‖heat p (u-x) (f x) - heat p (t-x) (f x)‖ ≤
      ((T-t)*L*logWeight (T-t)) * ((T-x)⁻¹ * (Real.sqrt (T-x))⁻¹) +
        (Real.sqrt (T-t)*B) * (T-x)⁻¹ := by
  have h₀ := sub_nonneg.mpr hx.2
  have h₁ := sub_le_sub_right ht x
  have h₂ := sub_le_sub_right hu.le x
  have hy := sub_pos.mpr (ht.trans_lt hu)
  have hd := sub_le_sub_left hx.2 T
  have hz := hy.trans_le hd
  have hlog := logWeight_mono hy hd ((sub_le_sub_left hx.1 T).trans hs)
  let W := f x + (T-x)⁻¹ • q
  have hrev : heat p (u-x) (f x) - heat p (t-x) (f x) =
      (heat p (u-x) W-heat p (t-x) W) - (T-x)⁻¹ • (heat p (u-x) q-heat p (t-x) q) := by
    simp only [W,← heatCLM_eq_heat p (u-x) (h₀.trans h₁),← heatCLM_eq_heat p (t-x) h₀,
      map_add,map_smul,smul_sub]
    abel
  rw [hrev]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have h := heat_change_pair p h₀ h₁ h₂ hz W
    rw [sub_sub_sub_cancel_right] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (hf.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog hL) (Real.sqrt_nonneg _))) (by positivity)).trans_eq ?_)
    ring
  · have h := heat_change_residue h₀ h₁ hq
    rw [sub_sub_sub_cancel_right] at h
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),mul_comm _ (T-x)⁻¹]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (sub_le_sub_right hu.le t)) hB)) (inv_pos.mpr hz).le

lemma early_change (hst : s ≤ t) (ht : t ≤ u) (hu : u < T) (hs : T-s ≤ 1)
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hq : ∀ r, 0 ≤ r → ‖heat p r q - q‖ ≤ Real.sqrt r * B)
    (hf : ∀ x ∈ Icc s t, ‖f x + (T-x)⁻¹ • q‖ ≤ L * logWeight (T-x) / Real.sqrt (T-x)) :
    ‖∫ x in s..t, heat p (u-x) (f x) - heat p (t-x) (f x)‖ ≤
      (2*L+B)*Real.sqrt (T-t)*logWeight (T-t) := by
  have hp := ht.trans_lt hu
  have hr := sub_pos.mpr hp
  obtain ⟨hi,h₁⟩ := weighted_pole hst hp
  obtain ⟨hj,h₂⟩ := pole_weight hst hp
  let D := (T-t)*L*logWeight (T-t)
  let E := Real.sqrt (T-t)*B
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hr.le hL) (logWeight_pos _).le
  have hE : 0 ≤ E := mul_nonneg (Real.sqrt_nonneg _) hB
  refine (intervalIntegral.norm_integral_le_of_norm_le hst (ae_of_all _ ?_)
    ((hi.const_mul D).add (hj.const_mul E))).trans ?_
  · intro x hx
    exact change_kernel ht hu hB hL hs hq (Ioc_subset_Icc_self hx) (hf x (Ioc_subset_Icc_self hx))
  have h₃ : (∫ x in s..t, (T-x)⁻¹) ≤ logWeight (T-t) := by
    rw [h₂,logWeight]
    linarith only [Real.log_nonpos (sub_pos.mpr (hst.trans_lt hp)).le hs,
      neg_le_abs (Real.log (T-t))]
  rw [intervalIntegral.integral_add (hi.const_mul D) (hj.const_mul E),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hD) (mul_le_mul_of_nonneg_left h₃ hE)).trans_eq ?_
  have heq : (T-t)*(2 / Real.sqrt (T-t)) = 2*Real.sqrt (T-t) := by
    have := Real.sqrt_pos.mpr hr
    field_simp
    nlinarith only [Real.sq_sqrt hr.le]
  unfold D E
  linarith only [congrArg (fun x => L*logWeight (T-t)*x) heq]

end FoldExit.Incoming
