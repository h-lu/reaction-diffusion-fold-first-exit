module

public import Solution.Incoming.ActualDifference

@[expose] public section

/-! # Combining the cutoff error, the two tails and the finite part -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry



def approachCost (A L B R F : ℝ) := 1+|A|+6*|L+2*B|+3*|F|+|R|

lemma approachCost_pos (A L B R F : ℝ) : 0 < approachCost A L B R F := by
  unfold approachCost
  positivity

lemma approach_bound {e a d A L B R F : ℝ} {x y z u v w : X}
    (ha : a ∈ Ioc (0:ℝ) 1) (he : 0 < e) (hd : d ∈ Ioc (0:ℝ) (a^2))
    (h₀ : ‖u-v‖ ≤ A*a^3)
    (h₁ : ‖x-y‖ ≤ ‖u-v‖ + tailBound L (2*B) (R*e) (a^2) d)
    (h₂ : ‖y-w-z‖ ≤ F*Real.sqrt d*logWeight d) :
    ‖x-w-z‖ ≤ approachCost A L B R F * (a*logWeight (a^2) + e*d^(-(3/2:ℝ))) := by
  have hp := ha.1
  have hdp := hd.1
  have ha' := pow_le_one₀ hp.le ha.2 (n := 2)
  have hm := log_half_mono hd.1 ha' hd.2
  rw [Real.sqrt_sq hp.le] at hm
  have h₃ := (pow_le_of_le_one hp.le ha.2 (by decide : (3:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_right hp.le (logWeight_one (a^2)))
  have h₄ := h₀.trans (mul_le_mul (le_abs_self _) h₃ (pow_nonneg hp.le _) (abs_nonneg _))
  have h₅ : ‖y-w-z‖ ≤ 3*|F| * (a*logWeight (a^2)) := by
    rw [mul_assoc] at h₂
    exact h₂.trans ((mul_le_mul (le_abs_self _) hm (mul_nonneg (Real.sqrt_nonneg _)
      (logWeight_pos _).le) (abs_nonneg _)).trans_eq (by ring))
  have hx : ‖x-w-z‖ ≤ ‖x-y‖+‖y-w-z‖ := by
    rw [show x-w-z = x-y+(y-w-z) by abel]
    exact norm_add_le _ _
  have hD := mul_nonneg hp.le (logWeight_pos (a^2)).le
  have hE : 0 ≤ e*d^(-(3/2:ℝ)) := by positivity
  have h₆ := mul_le_mul_of_nonneg_right (le_abs_self (L+2*B)) hD
  have h₇ := mul_le_mul_of_nonneg_right (le_abs_self R) hE
  have h₈ := mul_nonneg (show 0 ≤ 1+|R| by positivity) hD
  have h₉ := mul_nonneg (show 0 ≤ 1+|A|+6*|L+2*B|+3*|F| by positivity) hE
  unfold tailBound at h₁
  rw [Real.sqrt_sq hp.le] at h₁
  unfold approachCost
  linarith only [hx,h₁,h₄,h₅,h₆,h₇,h₈,h₉]

end FoldExit.Incoming
