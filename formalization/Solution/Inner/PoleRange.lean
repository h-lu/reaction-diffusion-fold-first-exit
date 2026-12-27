module

public import Solution.Inner.WeightedError

@[expose] public section

/-! # Small parameter conditions for the weighted bootstrap -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {r x y v D F R B : ℝ}

def initialEnvelope (K C : ℝ) := (C*radius)^2*fixedCost K
def finalEnvelope (K C D : ℝ) :=
  initialEnvelope K C+(nearRegular K C D*radius+nearSingular K C D)

lemma initialEnvelope_pos (hk : 0 < K) (hc : 0 < C) : 0 < initialEnvelope K C := by
  have := radius_pos
  have := fixedCost_pos hk
  unfold initialEnvelope
  positivity

lemma initial_final (hk : 0 < K) (hc : 0 < C) (hd : 0 < D) :
    initialEnvelope K C ≤ finalEnvelope K C D := by
  have := nearRegular_pos hk hc hd
  have := nearSingular_pos hk hc hd
  have := radius_pos
  exact le_add_of_nonneg_right (by positivity)

structure PoleRange (a K C : ℝ) : Prop extends LeftRange a K where
  small : envelope K C*a ≤ 1
  logs : fieldLogCost C*a^9 ≤ 1
  slow : fieldEnvelope K (envelope K C)*a^6 < 1
  result : finalEnvelope K C (envelope K C)*a^6 < 1

lemma pole_range (K C : ℝ) : ∀ᶠ e in 𝓝[>] (0:ℝ), PoleRange (unitOf e) K C := by
  filter_upwards [left_range K,small_power (envelope K C) (by decide : 0 < 1) one_pos,
    small_power (fieldLogCost C) (by decide : 0 < 9) one_pos,
    small_power (fieldEnvelope K (envelope K C)) (by decide : 0 < 6) one_pos,
    small_power (finalEnvelope K C (envelope K C)) (by decide : 0 < 6) one_pos]
    with e h h₁ h₂ h₃ h₄
  rw [pow_one] at h₁
  exact ⟨h,h₁.le,h₂.le,h₃,h₄⟩

lemma Comparison.inside (h : Comparison q e a K t u δ) (l : LeftRange a K)
    (hs : s ∈ Icc (-64) t) :
    s ∈ Icc (-length a) t ∧ s ∈ Ico (-64) q.pole ∧ a^16 ≤ q.pole-s ∧ -length a/2 ≤ s :=
  ⟨⟨by linarith only [l.long,hs.1],hs.2⟩,⟨hs.1,h.before hs.2⟩,
    by linarith only [hs.2,h.stop],by linarith only [l.long,hs.1]⟩

lemma Comparison.log_allowed (h : Comparison q e a K t u δ) (l : PoleRange a K C)
    (p : PoleControl q C) (hs : s ∈ Icc (-64) t) :
    |q.logTerm e s| ≤ (a^10)⁻¹ := by
  obtain ⟨_,hi,hd,_⟩ := h.inside l.toLeftRange hs
  refine (h.powers.pole_logs h.coeff p hi hd).1.trans ?_
  have := h.powers.pos
  field_simp
  exact l.logs

end FoldExit.Inner
