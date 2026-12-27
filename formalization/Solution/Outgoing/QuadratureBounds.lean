module

public import Solution.Outgoing.OutgoingGap

public section

/-! # Bounds after subtracting the singular terms of the exit integrals -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {a b c k d z m C H : ℝ} {f : ℝ → ℝ} {S : ℝ → X}

lemma time_bound {u D : ℝ}
    (hz : 0 < z) (hk : 0 < k) (hm : 0 < m)
    (hu : m*z^2 ≤ u) (h₂ : |u-k*z^2| ≤ D*z^3)
    (h₃ : |u-k*z^2-c*z^3| ≤ C*z^4) :
    |1/u-1/(k*z^2)+c/(k^2*z)| ≤ (k*C+|c| *D)/(m*k^2) := by
  have hp := lt_of_lt_of_le (by positivity : 0 < m*z^2) hu
  have he : (1/u-1/(k*z^2)+c/(k^2*z))*(u*k^2*z^2) =
      c*z*(u-k*z^2) - k*(u-k*z^2-c*z^3) := by
    field_simp
    ring
  have h₁ : |c*z*(u-k*z^2) - k*(u-k*z^2-c*z^3)| ≤ (k*C+|c| *D)*z^4 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul c,abs_of_pos hz,abs_mul k,abs_of_pos hk]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (mul_le_mul_of_nonneg_left h₃ hk.le)).trans_eq (by ring)
  have h₄ : m*k^2*z^4 ≤ u*k^2*z^2 := by
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ k^2*z^2 by positivity)]
  rw [← he,abs_mul,abs_of_pos (show 0 < u*k^2*z^2 by positivity)] at h₁
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hz 4)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)).trans h₁

lemma field_bound {u D : ℝ} {v w P : X}
    (hz : 0 < z) (hk : 0 < k) (hm : 0 < m)
    (hu : m*z^2 ≤ u) (h₂ : |u-k*z^2| ≤ D*z^3) (hv : ‖v-w-z • P‖ ≤ H*z^2) :
    ‖u⁻¹ • (v-w) - (k*z)⁻¹ • P‖ ≤ (k*H+D*‖P‖)/(m*k) := by
  have hp := lt_of_lt_of_le (by positivity : 0 < m*z^2) hu
  have he : (u*k*z) • (u⁻¹ • (v-w) - (k*z)⁻¹ • P) =
      (k*z) • (v-w-z • P) - (u-k*z^2) • P := by
    rw [smul_sub,smul_smul,smul_smul,show u*k*z*u⁻¹ = k*z by field_simp,
      show u*k*z*(k*z)⁻¹ = u by field_simp,smul_sub _ (v-w) (z • P),smul_smul,sub_smul,
      show k*z*z = k*z^2 by ring]
    abel
  have h₁ : ‖(k*z) • (v-w-z • P) - (u-k*z^2) • P‖ ≤ (k*H+D*‖P‖)*z^3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (mul_pos hk hz)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity))
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))).trans_eq (by ring)
  have h₄ : m*k*z^3 ≤ u*k*z := by
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ k*z by positivity)]
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < u*k*z by positivity),mul_comm (u*k*z)] at h₁
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hz 3)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₄ (norm_nonneg _)).trans h₁

end FoldExit.Outgoing
