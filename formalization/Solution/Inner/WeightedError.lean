module

public import Solution.Inner.RegularError

@[expose] public section

/-! # The nonlinear defect in the equation weighted by the Airy square -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {r x y v D F R B : ℝ}

def nearRegular (K C D : ℝ) := C^2*K*regularCost D (fieldEnvelope K D)
def nearSingular (K C D : ℝ) := C^2*K*(D^2+cubicCost D)

lemma nearRegular_pos (hk : 0 < K) (hc : 0 < C) (hd : 0 < D) : 0 < nearRegular K C D := by
  have := fieldEnvelope_pos hk hd
  have := radius_pos
  unfold nearRegular regularCost
  positivity

lemma nearSingular_pos (hk : 0 < K) (hc : 0 < C) (hd : 0 < D) : 0 < nearSingular K C D := by
  unfold nearSingular cubicCost
  positivity

lemma Truncated.quadratic (h : Truncated q a s x D) (p : Scale e a) (b : q.bounded K) :
    (q.pole-s)^2*|q.k*(x-q.W s)^2/η e| ≤ K*D^2*a^30/(q.pole-s)^2 := by
  have ha := p.pos
  have hr := (pow_pos ha 16).trans_le h.dist.1
  have he := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (abs_nonneg _)) h.error 2
  rw [mul_pow,mul_pow,sq_abs] at he
  rw [abs_div,abs_mul,abs_of_pos b.kpos,abs_of_nonneg (sq_nonneg _),p.eta,
    abs_of_pos (pow_pos ha 32),le_div_iff₀ (sq_pos_of_pos hr)]
  have hk := b.pos
  have hh := mul_le_mul b.fold.2 he (by positivity) hk.le
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (pow_pos ha 32)]
  linarith only [hh]

lemma Truncated.weighted_error (h : Truncated q a s x D) (p : Scale e a) (b : q.bounded K)
    (hy : q.Y s ≤ C*(q.pole-s)) (hy' : 0 < q.Y s)
    (hv : v ≤ fieldEnvelope K D*a^6)
    (hd : |y| ≤ K*meanRemainder q a s x v (a^15)) :
    |q.Y s^2*(q.k*(x-q.W s)^2/η e+y)| ≤
      nearRegular K C D*a^6+nearSingular K C D*a^30/(q.pole-s)^2 := by
  have hk := b.pos
  have h₁ := h.remainder p hv (fieldEnvelope_pos hk h.pos).le
  have h₂ := (mul_le_mul_of_nonneg_left hd (sq_nonneg (q.pole-s))).trans
    (le_trans (le_of_eq (mul_left_comm _ _ _)) (mul_le_mul_of_nonneg_left h₁ hk.le))
  have h₃ := add_le_add (h.quadratic p b) h₂
  rw [← mul_add] at h₃
  rw [abs_mul,abs_of_nonneg (sq_nonneg (q.Y s))]
  refine (mul_le_mul (pow_le_pow_left₀ hy'.le hy 2) (abs_add_le _ _)
    (abs_nonneg _) (sq_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₃ (sq_nonneg C)).trans_eq
    (by unfold nearRegular nearSingular; ring)

end FoldExit.Inner
