module

public import Solution.Inner.PoleIntegration

public section

/-! # No loss of control on the observed interval up to the pole cutoff -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {r x y v D F R B : ℝ}

lemma Comparison.weighted_controlled (h : Comparison q e a K t u δ) (l : PoleRange a K C)
    (p : PoleControl q C) : controlled q e t u := by
  intro s hs
  have ht := hs.1.trans hs.2
  have hd := envelope_pos h.coeff.pos p.pos
  have h₀ : |weighted q e u (-64)| < 1 :=
    (h.entry_weight l.toLeftRange p ht).trans_lt
      ((mul_le_mul_of_nonneg_right (initial_final h.coeff.pos p.pos hd)
        (pow_nonneg h.powers.pos.le 6)).trans_lt l.result)
  by_contra! hbad
  obtain ⟨y,hy,he,hprior⟩ := first_level hs.1
    ((h.weighted_cont l.toLeftRange).abs.mono (Icc_subset_Icc_right hs.2)) h₀ hbad.le
  have hc : controlled q e y u := by
    intro z hz
    rcases hz.2.eq_or_lt with rfl|hz'
    · exact he.le
    exact (hprior _ ⟨hz.1,hz'⟩).le
  exact he.not_lt ((h.integrate l p ⟨hy.1.le,hy.2.trans hs.2⟩ hc).trans_lt l.result)

theorem Comparison.passage (h : Comparison q e a K t u δ) (l : PoleRange a K C)
    (p : PoleControl q C) (hs : s ∈ Icc (-64) t) :
    (q.pole-s)^2*|q.defect e u s| ≤ C^2*finalEnvelope K C (envelope K C)*a^6 ∧
    δ s ≤ fieldEnvelope K (envelope K C)*a^6 ∧
    Truncated q a s (u s) (envelope K C) ∧ confined a u s := by
  have hc : controlled q e s u :=
    fun y hy => h.weighted_controlled l p y ⟨hy.1,hy.2.trans hs.2⟩
  obtain ⟨hf,hv,hu⟩ := h.segment l p hs hc
  exact ⟨(weighted_control p h.coeff ⟨hs.1,h.before hs.2⟩).trans
    ((mul_le_mul_of_nonneg_left (h.integrate l p hs hc) (sq_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm),hv,hf,hu⟩

theorem Comparison.confine (h : Comparison q e a K t u δ) (l : PoleRange a K C)
    (p : PoleControl q C) : confined a u t := by
  rcases le_total t (-64) with ht|ht
  · exact h.confined_left l.toLeftRange (right_mem_Icc.mpr h.start) ht
  exact (h.passage l p (right_mem_Icc.mpr ht)).2.2.2

end FoldExit.Inner
