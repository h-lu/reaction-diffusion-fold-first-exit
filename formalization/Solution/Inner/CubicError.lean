module

public import Solution.Inner.PoleField

@[expose] public section

/-! # Weight the cubic error before integrating through the pole region -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {r x y v D F R B : ℝ}

def cubicCost (D : ℝ) := D^4+3*D^2*D
def regularCost (D B : ℝ) := D^2+radius^2+radius*D+radius^2*B+radius*D+radius^2

lemma Truncated.cube (h : Truncated q a s x D) (p : Scale e a) :
    (q.pole-s)^4*|x^3-q.W s^3| ≤ 3*D^2*D*a^31 := by
  let r := q.pole-s
  have hr : 0 < r := (pow_pos p.pos 16).trans_le h.dist.1
  have hx : |r*x| ≤ D := by rw [abs_mul,abs_of_pos hr]; exact h.mean
  have hw : |r*q.W s| ≤ D := by rw [abs_mul,abs_of_pos hr]; exact h.airy
  have hc := cube_change hx hw
  rw [mul_pow,mul_pow,← mul_sub,abs_mul,abs_of_pos (pow_pos hr 3),
    ← mul_sub,abs_mul,abs_of_pos hr] at hc
  change r^4*|x^3-q.W s^3| ≤ _
  have he : r^2*|x-q.W s| ≤ D*a^31 := h.error
  linarith only [mul_le_mul_of_nonneg_left hc hr.le,
    mul_le_mul_of_nonneg_left he (sq_nonneg D)]

lemma Truncated.singular (h : Truncated q a s x D) (p : Scale e a) :
    (q.pole-s)^2*(a^32*x^4+|x^3-q.W s^3|) ≤ cubicCost D*a^30/(q.pole-s)^2 := by
  have ha := p.pos
  have hr := (pow_pos ha 16).trans_le h.dist.1
  have hf := pow_le_pow_left₀ (mul_nonneg hr.le (abs_nonneg _)) h.mean 4
  rw [mul_pow,show |x|^4=x^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]] at hf
  rw [le_div_iff₀ (sq_pos_of_pos hr)]
  have hd := h.pos
  unfold cubicCost
  linarith only [h.cube p,mul_le_mul_of_nonneg_left hf (pow_nonneg ha.le 32),
    mul_le_mul_of_nonneg_left (p.order (by decide : 30 ≤ 32)) (pow_nonneg hd.le 4),
    mul_le_mul_of_nonneg_left (p.order (by decide : 30 ≤ 31)) (pow_nonneg hd.le 3)]

end FoldExit.Inner
