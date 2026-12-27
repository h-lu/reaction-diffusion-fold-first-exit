module

public import Solution.Inner.ScalarErrors

public section

/-! # Scaling the fourth order error and the mixed term -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {x y R B N D P T F A h v w J : ℝ}

lemma Scale.taylor (h : Scale e a) (hC : 0 ≤ C)
    (hw : w ∈ Icc (0:ℝ) (L*a^60)) (h₁ : C ≤ K) (h₂ : C*L ≤ K)
    (h₃ : C*L^2 ≤ K) :
    C*((η e*x)^4 + (η e*x)^2*w+w^2) ≤ e*(K*(a^32*x^4+a^28*x^2+a^24)) := by
  have hp := h.pos
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (le_refl ((η e*x)^4)) (mul_le_mul_of_nonneg_left hw.2 (sq_nonneg (η e*x))))
    (pow_le_pow_left₀ hw.1 hw.2 2)) hC
  refine h₄.trans ?_
  rw [h.eta,h.parameter]
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ a^128*x^4 by positivity),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ a^124*x^2 by positivity),
    mul_le_mul_of_nonneg_right h₃ (pow_nonneg hp.le 120)]

lemma Scale.mixed (h : Scale e a) (hw : |w| ≤ K*(e*(a^10)⁻¹)) (x : ℝ) :
    |η e*x*w| ≤ e*(K*(a^22*|x|)) := by
  have hp := h.pos
  rw [abs_mul,abs_mul,abs_of_pos (eta_positive h.eps)]
  refine (mul_le_mul_of_nonneg_left hw (mul_nonneg (eta_positive h.eps).le (abs_nonneg _))).trans ?_
  rw [h.eta]
  exact le_of_eq (by field_simp)

end FoldExit.Inner
