module

public import Solution.Inner.NegativeControl

public section

/-! # After half the negative interval the initial mean error is negligible -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

lemma Comparison.confined_left (h : Comparison q e a K t u δ) (l : LeftRange a K)
    (hs : s ∈ Icc (-length a) t) (hs' : s ≤ -64) : confined a u s := by
  intro y hy
  have hy' : y ∈ Icc (-length a) t := ⟨hy.1,hy.2.trans hs.2⟩
  have hz := hy.2.trans hs'
  exact (h.left_size hy' hz (h.control l hy' hz)).trans (l.confine h.powers)

lemma Comparison.damped (h : Comparison q e a K t u δ) (l : LeftRange a K)
    (hs : s ∈ Icc (-length a/2) t) (hs' : s ≤ -64) :
    |u s-q.W s| ≤ dampedMean K*a^22 := by
  have hp := h.powers
  have ha := hp.pos
  have hk := h.coeff.pos
  have hi : s ∈ Icc (-length a) t := ⟨by linarith only [l.long,hs.1],hs.2⟩
  have he := hp.exp_decay (s := -length a) (t := s) (by linarith only [l.long,hs.1])
  have hm := h.control l hi hs'
  refine (h.damping l hi hs' hm).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right he (show 0 ≤ K*a^10 by positivity)
  unfold dampedMean
  linarith only [h₁,mul_le_mul_of_nonneg_left (hp.order (by decide : 22 ≤ 26)) hk.le,
    mul_le_mul_of_nonneg_left (hp.order (by decide : 22 ≤ 24)) (leftForce_pos hk).le]

lemma shift_bound (h : q.bounded K) : |q.shift| ≤ 6*K := by
  have hk := h.pos
  have h₁ : 3/16 ≤ 2*q.k*q.ν := by nlinarith only [h.fold.1,h.drift.1]
  have h₂ : 0 < 2*q.k*q.ν := by linarith only [h₁]
  rw [ScalarData.shift,timeLog,abs_div,abs_of_pos h₂,div_le_iff₀ h₂]
  linarith only [h.slope,mul_le_mul_of_nonneg_left h₁ hk.le,hk]

end FoldExit.Inner
