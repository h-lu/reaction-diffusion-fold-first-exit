module

public import Solution.Inner.CubicError

public section

/-! # All remaining terms in the weighted mean discrepancy -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {r x y v D F R B : ℝ}

lemma Truncated.regular (h : Truncated q a s x D) (p : Scale e a) (hv : v ≤ B*a^6)
    (hb : 0 ≤ B) :
    (q.pole-s)^2*(a^28*x^2+a^24+a^22*|x| + v+|s| * |x-q.W s| + a^15) ≤
      regularCost D B*a^6 := by
  have ha := p.pos
  have hd := h.pos
  have hr := (pow_pos ha 16).trans_le h.dist.1
  have hp := radius_pos
  have h₁ := pow_le_pow_left₀ (mul_nonneg hr.le (abs_nonneg _)) h.mean 2
  rw [mul_pow,sq_abs] at h₁
  have h₂ := pow_le_pow_left₀ hr.le h.dist.2 2
  have h₃ := mul_le_mul h.dist.2 h.mean (mul_nonneg hr.le (abs_nonneg _)) hp.le
  have h₄ := mul_le_mul hv h₂ (sq_nonneg _) (by positivity)
  have h₅ := mul_le_mul h.time h.error (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hp.le
  unfold regularCost
  linarith only [h₄,h₅,mul_le_mul h₁ (p.order (by decide : 6 ≤ 28))
      (pow_nonneg ha.le _) (sq_nonneg _),
    mul_le_mul h₂ (p.order (by decide : 6 ≤ 24)) (pow_nonneg ha.le _) (sq_nonneg _),
    mul_le_mul h₃ (p.order (by decide : 6 ≤ 22)) (pow_nonneg ha.le _) (by positivity),
    mul_le_mul h₂ (p.order (by decide : 6 ≤ 15)) (pow_nonneg ha.le _) (sq_nonneg _),
    mul_le_mul_of_nonneg_left (p.order (by decide : 6 ≤ 31)) (mul_nonneg hp.le hd.le)]

lemma Truncated.remainder (h : Truncated q a s x D) (p : Scale e a) (hv : v ≤ B*a^6)
    (hb : 0 ≤ B) :
    (q.pole-s)^2*meanRemainder q a s x v (a^15) ≤
      regularCost D B*a^6 + cubicCost D*a^30/(q.pole-s)^2 := by
  unfold meanRemainder
  linarith only [h.regular p hv hb,h.singular p]

end FoldExit.Inner
