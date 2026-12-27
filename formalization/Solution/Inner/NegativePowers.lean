module

public import Solution.Inner.NegativeData

public section

/-! # Power estimates for the nonlinear terms in the mean equation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

lemma Scale.mean_powers (h : Scale e a) {x : ℝ} (hx : |x| ≤ 6*(a^2)⁻¹) :
    a^32*x^4 ≤ 1296*a^24 ∧ a^28*x^2 ≤ 36*a^24 ∧
    a^22*|x| ≤ 6*a^20 ∧ a^32*x^2 ≤ 36*a^28 := by
  have hp := h.pos
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) hx 4
  rw [sq_abs] at h₂
  rw [show |x|^4=x^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]] at h₄
  refine ⟨(mul_le_mul_of_nonneg_left h₄ (pow_nonneg hp.le 32)).trans_eq ?_,
    (mul_le_mul_of_nonneg_left h₂ (pow_nonneg hp.le 28)).trans_eq ?_,
    (mul_le_mul_of_nonneg_left hx (pow_nonneg hp.le 22)).trans_eq ?_,
    (mul_le_mul_of_nonneg_left h₂ (pow_nonneg hp.le 32)).trans_eq ?_⟩ <;> field_simp <;> ring

lemma cube_change {x y R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |x^3-y^3| ≤ 3*R^2*|x-y| := by
  rw [show x^3-y^3=(x^2+x*y+y^2)*(x-y) by ring,abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hp := (abs_nonneg _).trans hx
  have hf : |x^2| ≤ R^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hg : |y^2| ≤ R^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy _
  have hh : |x*y| ≤ R^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul hx hy (abs_nonneg _) hp
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add hf hh)) hg).trans_eq (by ring))

end FoldExit.Inner
