module

public import Solution.Incoming.LinearLower
public import Solution.Incoming.StripHelpers

@[expose] public section

/-! # The mean-normalized L² norm on the entrance layer

The target of the coefficient map is the existing Hilbert space of
square-summable sequences. Its norm is the frozen spatial norm at zero.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

def coefficients (p : Model) := shiftCLM p (zero_le_one : (0:ℝ) ≤ 1)

lemma coefficients_apply (p : Model) (u : X) (j : ℕ) :
    coefficients p u j = coef p u j := by
  simpa only [coefficients,coefS,coef,zero_div,Real.rpow_zero,div_one,Real.sqrt_eq_rpow]
    using coefS_shiftCLM p (zero_le_one : (0:ℝ) ≤ 1) u j

lemma coefficients_norm (p : Model) (u : X) :
    ‖coefficients p u‖ = spatial p 0 u := by
  rw [← Real.sqrt_sq (norm_nonneg _),norm_sq_eq_tsum]
  simp only [coefficients_apply,spatial,↓reduceIte]

lemma energy_le (p : Model) (u : X) : spatial p 0 u ≤ ‖u‖ := by
  rw [← coefficients_norm]
  exact norm_shiftCLM_le _ _ _

lemma energy_triangle (p : Model) (u v : X) :
    spatial p 0 (u+v) ≤ spatial p 0 u + spatial p 0 v := by
  simp only [← coefficients_norm,map_add]
  exact norm_add_le _ _

lemma energy_dist (p : Model) (u v w : X) :
    spatial p 0 (u-w) ≤ spatial p 0 (u-v) + spatial p 0 (v-w) := by
  simpa only [sub_add_sub_cancel] using energy_triangle p (u-v) (v-w)

lemma energy_project (p : Model) (n : ℕ) (u : X) :
    spatial p 0 (proj n u) ≤ spatial p 0 u := by
  have h : coefficients p (proj n u) = proj n (coefficients p u) := by
    ext j
    simp only [coefficients_apply,coef,proj_apply]
    split <;> simp
  rw [← coefficients_norm,h,← coefficients_norm]
  exact norm_proj_le _ _

lemma energy_Q (p : Model) (u : X) :
    spatial p 0 (Q u) ≤ spatial p 0 u := by
  have h : coefficients p (Q u) = Q (coefficients p u) := by
    ext j
    simp only [coefficients_apply,coef,Q_apply]
    split <;> simp
  rw [← coefficients_norm,h,← coefficients_norm]
  exact norm_Q_le _

lemma coefficients_heat (p : Model) {s : ℝ} (hs : 0 ≤ s) (u : X) :
    coefficients p (heat p s u) = heat p s (coefficients p u) := by
  ext j
  rw [coefficients_apply,heat_apply p s hs,coefficients_apply,coef,coef,heat_apply p s hs,
    mul_div_assoc]

lemma energy_heat (p : Model) {s : ℝ} (hs : 0 ≤ s) (u : X) :
    spatial p 0 (heat p s u) ≤ spatial p 0 u := by
  rw [← coefficients_norm,coefficients_heat p hs,← coefficients_norm]
  exact norm_heat_le p hs _

lemma energy_parseval {p : Model} (hL : 0 < p.L) (u : X) :
    spatial p 0 u ^ 2 = (∫ x in -(p.L/2)..(p.L/2), value p u x ^ 2) / p.L := by
  rw [← coefficients_norm,norm_sq_eq_tsum]
  simpa only [coefficients_apply,sq] using tsum_coef_mul_eq_integral hL u u

lemma energy_domination {p : Model} (hL : 0 < p.L) {u v : X} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ domK p, |value p u x| ≤ M * |value p v x|) :
    spatial p 0 u ≤ M * spatial p 0 v := by
  have hv : 0 ≤ spatial p 0 v := by rw [← coefficients_norm]; exact norm_nonneg _
  refine le_of_sq_le_sq ?_ (mul_nonneg hM hv)
  rw [mul_pow,energy_parseval hL,energy_parseval hL,← mul_div_assoc,
    ← intervalIntegral.integral_const_mul]
  refine div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (by linarith only [hL])
    (((continuous_value hL u).pow 2).intervalIntegrable _ _)
    ((continuous_const.mul ((continuous_value hL v).pow 2)).intervalIntegrable _ _) ?_) hL.le
  intro x hx
  have hs := pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
  rwa [sq_abs,mul_pow,sq_abs] at hs

lemma energy_slow_displacement {p : Model} {n : ℕ} {e t T M : ℝ} {w : X} {G v : ℝ → X}
    (he : 0 ≤ e) (ht : t ∈ Icc 0 T)
    (hm : mild p n e 0 (Icc 0 T) w (fun s => e • G s) v)
    (hb : ∀ s ∈ Icc 0 t, ‖G s‖ ≤ M) :
    spatial p 0 (v t - w) ≤ Real.sqrt (e*t) * ‖w‖ + e*t*M := by
  have hu := (hm.2.2 t ht).2.2
  rw [sub_zero] at hu
  rw [hu,add_sub_right_comm]
  refine (energy_triangle p _ _).trans (add_le_add (spatial_zero_heat_sub_le
    (mul_nonneg he ht.1) w) ((energy_le p _).trans ?_))
  calc
    _ ≤ ∫ _s in (0:ℝ)..t, e*M := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ ?_) intervalIntegrable_const
      intro s hs
      refine (norm_heat_le p (mul_nonneg he (sub_nonneg.mpr hs.2)) _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
      exact mul_le_mul_of_nonneg_left (hb s (Ioc_subset_Icc_self hs)) he
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]; ring

end FoldExit.Incoming
