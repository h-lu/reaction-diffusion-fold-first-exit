module

public import Solution.Inner.MeanAccounting

public section

/-! # Expansion of bounded linear observables of the trial field -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

lemma Scale.inv_ten (h : Scale e a) : 1 ≤ (a^10)⁻¹ :=
  one_le_inv₀ (pow_pos h.pos _) |>.mpr (pow_le_one₀ h.pos.le h.unit)

lemma trial_norm {v w z ψ : X} {l L P : ℝ} (h : Scale e a)
    (hl : |l| ≤ (a^10)⁻¹) (hw : ‖w‖ ≤ L) (hψ : ‖ψ‖ ≤ P)
    (hv : ‖v-(z+e • (w+l • ψ))‖ / e ≤ 1) :
    ‖v-z‖ ≤ (1+L+P)*(e*(a^10)⁻¹) := by
  have h₁ := (div_le_iff₀ h.eps).mp hv
  have h₂ : ‖e • (w+l • ψ)‖ ≤ e*(L+(a^10)⁻¹*P) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.eps]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hw ?_)) h.eps.le
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hl hψ (norm_nonneg _) (zero_le_one.trans h.inv_ten)
  have h₃ : ‖z+e • (w+l • ψ)-z‖ ≤ e*(L+(a^10)⁻¹*P) := by rw [add_sub_cancel_left]; exact h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z+e • (w+l • ψ)) _).trans
    ((add_le_add h₁ h₃).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left h.inv_ten
    (mul_nonneg (show 0 ≤ 1+L from add_nonneg zero_le_one ((norm_nonneg _).trans hw)) h.eps.le)]

lemma linear_trial {v w V ψ : X} {l : ℝ} (A : X →L[ℝ] ℝ) (he : 0 < e) (hA : ‖A‖ ≤ K) :
    |A v-(η e^2*s)*A V-e*(A w+l*A ψ)| ≤
      e*(K*(‖v-((η e^2*s) • V+e • (w+l • ψ))‖/e)) := by
  let d := v-((η e^2*s) • V+e • (w+l • ψ))
  have heq : A v-(η e^2*s)*A V-e*(A w+l*A ψ) = A d := by
    simp only [d,map_sub,map_add,map_smul,smul_eq_mul]
    ring
  rw [heq]
  exact (A.le_of_opNorm_le hA d).trans_eq (by unfold d; field_simp)

lemma mixed_trial {v w V ψ : X} {l L P : ℝ} (h : Scale e a)
    (hl : |l| ≤ (a^10)⁻¹) (hw : ‖w‖ ≤ L) (hψ : ‖ψ‖ ≤ P)
    (hv : ‖v-((η e^2*s) • V+e • (w+l • ψ))‖ / e ≤ 1)
    (A : X →L[ℝ] ℝ) (hA : ‖A‖ ≤ C) (hK : C*(1+L+P) ≤ K) (t : ℝ) :
    |η e*t*(A v-(η e^2*s)*A V)| ≤ e*(K*(a^22*|t|)) := by
  refine h.mixed ?_ t
  have hh := A.le_of_opNorm_le hA (v-(η e^2*s) • V)
  rw [map_sub,map_smul,smul_eq_mul,Real.norm_eq_abs] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left (trial_norm h hl hw hψ hv)
    ((norm_nonneg _).trans hA)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hK (mul_nonneg h.eps.le (zero_le_one.trans h.inv_ten))

end FoldExit.Inner
