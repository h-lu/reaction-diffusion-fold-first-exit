module

public import Solution.Inner.DampedODE

@[expose] public section

/-! # Contraction of the mean on a controlled segment -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

def modest (q : ScalarData) (a K s : ℝ) (u δ : ℝ → ℝ) :=
  ∀ y ∈ Icc (-length a) s, K*|u y-q.W y| ≤ 1 ∧ δ y ≤ 1

lemma modest.one (hm : modest q a K s u δ) (hk : 1 ≤ K)
    {y : ℝ} (hy : y ∈ Icc (-length a) s) : |u y-q.W y| ≤ 1 :=
  (le_mul_of_one_le_left (abs_nonneg _) hk).trans (hm y hy).1

lemma Comparison.damping (h : Comparison q e a K t u δ) (l : LeftRange a K)
    (hs : s ∈ Icc (-length a) t) (hs' : s ≤ -64)
    (hm : modest q a K s u δ) :
    |u s-q.W s| ≤ Real.exp (-1*(s- -length a))*(K*a^10)+leftForce K*a^24 := by
  have hp := h.powers.pos
  have hk := h.coeff.pos
  have hc : ContinuousOn (fun y => u y-q.W y) (Icc (-length a) s) := by
    intro y hy
    exact ((h.regular y ⟨hy.1,hy.2.trans hs.2⟩).continuousAt.sub
      (w_deriv h.coeff (h.before (hy.2.trans hs.2))).continuousAt).continuousWithinAt
  refine (scalar_decay hs.1 (mul_nonneg (leftForce_pos hk).le (pow_nonneg hp.le 24))
    hc ?_).trans (add_le_add (mul_le_mul_of_nonneg_left h.initial (Real.exp_pos _).le) le_rfl)
  intro y hy
  have hy' : y ∈ Icc (-length a) t := ⟨hy.1.le,hy.2.trans hs.2⟩
  have hx := Ioc_subset_Icc_self hy
  refine ⟨_,_,difference_deriv h.coeff (h.before hy'.2) h.powers.eps (h.regular y hy'),?_,
    h.left_forcing l hy' (hy.2.trans hs') (hm.one h.coeff.one hx) (hm y hx).2⟩
  have h₁ : 2*q.k*q.W y ≤ -4 := h.coeff.damping (hy.2.trans hs')
  have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (u y-q.W y)) h.coeff.kpos.le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h.coeff.fold.2 (abs_nonneg (u y-q.W y)),
    (hm y hx).1]

lemma Comparison.coarse (h : Comparison q e a K t u δ) (l : LeftRange a K)
    (hs : s ∈ Icc (-length a) t) (hs' : s ≤ -64)
    (hm : modest q a K s u δ) : |u s-q.W s| ≤ leftMean K*a^10 := by
  have hk := h.coeff.pos
  have he := Real.exp_le_one_iff.mpr (by linarith only [hs.1] : -1*(s- -length a) ≤ 0)
  refine (h.damping l hs hs' hm).trans ?_
  rw [leftMean,add_mul]
  exact add_le_add (mul_le_of_le_one_left (mul_nonneg hk.le
    (pow_nonneg h.powers.pos.le _)) he)
    (mul_le_mul_of_nonneg_left (h.powers.order (by decide)) (leftForce_pos hk).le)

end FoldExit.Inner
