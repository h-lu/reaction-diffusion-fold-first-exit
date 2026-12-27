module

public import Solution.Inner.NegativeField

public section

/-! # First crossing argument for the two errors on the negative interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

lemma Comparison.control (h : Comparison q e a K t u δ) (l : LeftRange a K)
    (hs : s ∈ Icc (-length a) t) (hs' : s ≤ -64) : modest q a K s u δ := by
  let f := fun y => max (K*|u y-q.W y|) (δ y)
  have hk := h.coeff.pos
  have ha := h.powers.pos
  have h₁ : K*(leftMean K*a^10) < 1 := by rw [← mul_assoc]; exact l.mean
  have h₀ : f (-length a) < 1 := by
    refine max_lt ((mul_le_mul_of_nonneg_left (h.initial.trans ?_) hk.le).trans_lt h₁)
      ((h.matched.trans ?_).trans_lt l.field)
    · exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (leftForce_pos hk).le) (pow_nonneg ha.le _)
    exact mul_le_mul_of_nonneg_right (by
      unfold leftField
      have := leftMean_pos hk
      nlinarith only [hk,mul_pos hk this]) (pow_nonneg ha.le _)
  have hc : ContinuousOn f (Icc (-length a) t) := by
    have hu : ContinuousOn u (Icc (-length a) t) :=
      fun y hy => (h.regular y hy).continuousAt.continuousWithinAt
    have hw : ContinuousOn q.W (Icc (-length a) t) :=
      fun y hy => (w_deriv h.coeff (h.before hy.2)).continuousAt.continuousWithinAt
    exact ((continuousOn_const (c := K)).mul (hu.sub hw).abs).sup h.continuous
  intro y hy
  apply max_le_iff.mp
  change f y ≤ 1
  by_contra! hbad
  obtain ⟨b,hb,he,hprior⟩ := first_level hy.1
    (hc.mono (Icc_subset_Icc_right (hy.2.trans hs.2))) h₀ hbad.le
  have hm : modest q a K b u δ := by
    intro v hv
    apply max_le_iff.mp
    change f v ≤ 1
    rcases hv.2.eq_or_lt with rfl|hv'
    · exact he.le
    exact (hprior _ ⟨hv.1,hv'⟩).le
  have hx : b ∈ Icc (-length a) t := ⟨hb.1.le,hb.2.trans (hy.2.trans hs.2)⟩
  have hz := hb.2.trans (hy.2.trans hs')
  exact he.not_lt (max_lt ((mul_le_mul_of_nonneg_left (h.coarse l hx hz hm) hk.le).trans_lt h₁)
    ((h.left_field l hx hz hm).trans_lt l.field))

end FoldExit.Inner
