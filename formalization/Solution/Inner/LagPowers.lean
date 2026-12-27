module

public import Solution.Inner.FieldOverlap

public section

/-! # Exact overlap powers for the signed lag and the slow field deviation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {E M : ℝ}
    {e a d L K : ℝ} {z : Contact} {x : Input} {y P : ℝ → X} {pStar : X} {n : ℕ}

lemma Scale.sqrt_gap (h : Scale e a) : Real.sqrt (a^60) = a^30 := by
  rw [show a^60 = (a^30)^2 by ring,Real.sqrt_sq (pow_nonneg h.pos.le _)]

lemma Scale.sqrt_length (_h : Scale e a) : Real.sqrt (length a) = (a^2)⁻¹ := by
  rw [length,Real.sqrt_inv,show a^4 = (a^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]

lemma Scale.leading_cost (h : Scale e a) :
    e / Real.sqrt (a^60) + e^2/(a^60)^(5/2:ℝ) ≤ 2*a^42 := by
  have hp := h.pos
  rw [h.sqrt_gap,h.parameter,← Real.rpow_natCast_mul hp.le,
    show ((60:ℕ):ℝ)*(5/2:ℝ)=(150:ℕ) by norm_num,Real.rpow_natCast,
    show a^96/a^30 = a^66 by field_simp,
    show (a^96)^2/a^150 = a^42 by field_simp]
  linarith only [h.order (by decide : 42 ≤ 66)]

lemma Scale.log_cost (h : Scale e a) :
    e*logWeight (a^60) ≤ 60*a^84 := by
  have hp := h.pos
  have h₁ := sqrt_log_bound (sq_pos_of_pos hp) (pow_le_one₀ hp.le h.unit)
  rw [Real.sqrt_sq hp.le] at h₁
  have h₂ : logWeight (a^60) ≤ 30*logWeight (a^2) := by
    rw [logWeight,logWeight,show a^60=(a^2)^30 by ring,Real.log_pow,abs_mul]
    norm_num
    linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (pow_nonneg hp.le 96)
  rw [h.parameter]
  refine h₃.trans ?_
  unfold logWeight
  linarith only [h.order (by decide : 84 ≤ 95),
    mul_le_mul_of_nonneg_left h₁ (pow_nonneg hp.le 95)]

lemma Scale.sqrt_cost (h : Scale e a) (hK : 0 ≤ K) :
    Real.sqrt (K * e * logWeight (a^60)) ≤ Real.sqrt (60*K)*a^42 := by
  rw [mul_assoc]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h.log_cost hK)).trans_eq ?_
  rw [show K*(60*a^84) = (60*K)*(a^42)^2 by ring,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (pow_nonneg h.pos.le 42)]

lemma Scale.leading_term (h : Scale e a) {k : ℝ} (hk : 0 < k) :
    e/(4*k*a^60) = η e * (4*k*length a)⁻¹ := by
  have := h.pos
  rw [h.eta,length,h.parameter]
  field_simp

end FoldExit.Inner
