module

public import Solution.Inner.PoleSegment

public section

/-! # Integration of the weighted first-order error -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {r x y v D F R B : ℝ}

lemma Comparison.weighted_cont (h : Comparison q e a K t u δ) (l : LeftRange a K) :
    ContinuousOn (weighted q e u) (Icc (-64) t) := by
  intro y hy
  have hr := h.regular y (h.inside l hy).1
  exact (weighted_deriv h.coeff (h.before hy.2) h.powers.eps hr).continuousAt.continuousWithinAt

theorem Comparison.integrate (h : Comparison q e a K t u δ) (l : PoleRange a K C)
    (p : PoleControl q C) (hs : s ∈ Icc (-64) t) (hc : controlled q e s u) :
    |weighted q e u s| ≤ finalEnvelope K C (envelope K C)*a^6 := by
  let D := envelope K C
  let B := nearRegular K C D
  let F := nearSingular K C D
  have hk := h.coeff.pos
  have hd : 0 < D := envelope_pos hk p.pos
  have hm : ContinuousOn (majorant q a B F) (Icc (-64) s) :=
    fun y hy => (majorant_deriv _ _ _ _ _ (h.before (hy.2.trans hs.2))).continuousAt.continuousWithinAt
  have hw := (h.weighted_cont l.toLeftRange).mono (Icc_subset_Icc_right hs.2)
  have h₁ := abs_majorant hs.1 hw hm (by
    intro y hy
    have hy' : y ∈ Icc (-64) t := ⟨hy.1.le,hy.2.le.trans hs.2⟩
    obtain ⟨hi,hi',_,hj⟩ := h.inside l.toLeftRange hy'
    have hs₁ : controlled q e y u := fun x hx => hc x ⟨hx.1,hx.2.trans hy.2.le⟩
    obtain ⟨hf,hv,hu⟩ := h.segment l p hy' hs₁
    have hm' := h.mean y hi (h.log_allowed l p hy') (hv.trans l.slow.le) (a^15)
      (Or.inr ⟨rfl,hj,hu⟩)
    have hp : 0 < q.Y y := yFun_pos h.coeff.kpos h.coeff.npos hi'.2
    exact ⟨_,_,weighted_deriv h.coeff hi'.2 h.powers.eps (h.regular y hi),
      majorant_deriv q a B F y hi'.2,
      hf.weighted_error h.powers h.coeff (p.values y hi').2.1 hp hv hm'⟩)
  have h₂ := h₁.trans (majorant_le h.powers h.coeff (nearRegular_pos hk p.pos hd).le
    (nearSingular_pos hk p.pos hd).le (hs.2.trans h.stop))
  have h₃ := h.entry_weight l.toLeftRange p (hs.1.trans hs.2)
  unfold B F D at h₂
  unfold finalEnvelope
  linarith only [h₂,h₃,abs_sub_abs_le_abs_sub (weighted q e u s) (weighted q e u (-64))]

end FoldExit.Inner
