module

public import Solution.Inner.PoleRange

@[expose] public section

/-! # Consequences of unit weighted error on a pre-pole segment -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {r x y v D F R B : ℝ}

def controlled (q : ScalarData) (e s : ℝ) (u : ℝ → ℝ) :=
  ∀ y ∈ Icc (-64) s, |weighted q e u y| ≤ 1

lemma Comparison.entry_weight (h : Comparison q e a K t u δ) (l : LeftRange a K)
    (p : PoleControl q C) (ht : -64 ≤ t) :
    |weighted q e u (-64)| ≤ initialEnvelope K C*a^6 := by
  have hs : (-64:ℝ) ∈ Ico (-64) q.pole := ⟨le_rfl,h.before ht⟩
  have hy := (p.values _ hs).2.1.trans (mul_le_mul_of_nonneg_left (pole_bounds h.coeff hs).1.2
    p.pos.le)
  have hv : 0 < q.Y (-64) := yFun_pos h.coeff.kpos h.coeff.npos hs.2
  have hd := (h.fixed l ⟨by linarith only [l.long],le_rfl⟩ ht).1
  rw [weighted,abs_mul,abs_of_nonneg (sq_nonneg (q.Y _))]
  exact (mul_le_mul (pow_le_pow_left₀ hv.le hy 2) hd (abs_nonneg _) (sq_nonneg _)).trans_eq
    (by unfold initialEnvelope; ring)

lemma Comparison.segment (h : Comparison q e a K t u δ) (l : PoleRange a K C)
    (p : PoleControl q C) (hs : s ∈ Icc (-64) t) (hc : controlled q e s u) :
    Truncated q a s (u s) (envelope K C) ∧
    δ s ≤ fieldEnvelope K (envelope K C)*a^6 ∧ confined a u s := by
  have ht := hs.1.trans hs.2
  have h₁ : ∀ y ∈ Icc (-64) s, Truncated q a y (u y) (envelope K C) := by
    intro y hy
    obtain ⟨_,hi,hd,_⟩ := h.inside l.toLeftRange (s := y) ⟨hy.1,hy.2.trans hs.2⟩
    exact h.powers.truncated p h.coeff hi hd (hc _ hy)
  refine ⟨h₁ _ (right_mem_Icc.mpr hs.1),h.field_segment l.toLeftRange hs
    (envelope_pos h.coeff.pos p.pos) l.small (h.log_allowed l p (left_mem_Icc.mpr ht)) h₁,?_⟩
  intro y hy
  rcases le_total y (-64) with ha|ha
  · exact (h.fixed l.toLeftRange ⟨by linarith only [l.long],le_rfl⟩ ht).2.2 y ⟨hy.1,ha⟩
  exact ((h₁ y ⟨ha,hy.2⟩).small h.powers l.small).1

end FoldExit.Inner
