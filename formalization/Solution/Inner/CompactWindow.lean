module

public import Solution.Inner.CompactRates

@[expose] public section

/-! # Placing a fixed pre-pole window in the growing observation interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {r x y v D F R B : ℝ}
variable {σ : ℝ}

lemma ell_large : ∀ᶠ e in 𝓝[>] (0:ℝ), 1 ≤ ell e := by
  filter_upwards [self_mem_nhdsWithin,eta_at_zero.eventually_lt_const (Real.exp_pos (-1))]
    with e he h
  have hp := eta_positive (show 0 < e from he)
  have hh := Real.log_le_log hp h.le
  rw [Real.log_exp] at hh
  rw [ell,one_div,Real.log_inv]
  linarith only [hh]

lemma eta_log (he : 0 < e) : η e*ell e ≤ 1 := by
  have hp := eta_positive he
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hp)) hp.le
  rw [mul_sub,mul_one,mul_one_div,div_self hp.ne'] at h
  exact h.trans (sub_le_self _ hp.le)

structure CompactRange (e a K C R σ : ℝ) : Prop where
  log : 1 ≤ ell e
  reach : 4*R ≤ length a
  near : a^16 ≤ σ
  neg : fixedCost K*a^6 ≤ 1
  pos : C^2*finalEnvelope K C (envelope K C)*a^6 ≤ σ^2

lemma compact_range (K C R : ℝ) (hσ : 0 < σ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), CompactRange e (unitOf e) K C R σ := by
  filter_upwards [ell_large,full_length (4*R),small_power 1 (by decide : 0 < 16) hσ,
    small_power (fixedCost K) (by decide : 0 < 6) one_pos,
    small_power (C^2*finalEnvelope K C (envelope K C)) (by decide : 0 < 6) (sq_pos_of_pos hσ)]
    with e he h₁ h₂ h₃ h₄
  rw [one_mul] at h₂
  exact ⟨he,h₁,h₂.le,h₃.le,h₄.le⟩

lemma Comparison.compact_errors (h : Comparison q e a K (poleCut q a) u δ)
    (l : PoleRange a K C) (p : PoleControl q C) (j : CompactRange e a K C R σ)
    (hs : s ∈ Icc (-R) (q.pole-σ)) :
    s ∈ Icc (-length a) (poleCut q a) ∧ δ s ≤ 1 ∧ |q.defect e u s| ≤ 1 := by
  have hl : -length a/4 ≤ s := by linarith only [j.reach,hs.1]
  have ht : s ≤ poleCut q a := hs.2.trans (sub_le_sub_left j.near _)
  refine ⟨⟨by linarith only [hl,l.long],ht⟩,?_⟩
  rcases le_total s (-64) with hx|hx
  · obtain ⟨hf,hv,_⟩ := h.fixed l.toLeftRange ⟨hl,hx⟩ ht
    exact ⟨hv.trans l.field.le,hf.trans j.neg⟩
  obtain ⟨hf,hv,_⟩ := h.passage l p ⟨hx,ht⟩
  have hσ := (pow_pos h.powers.pos 16).trans_le j.near
  have hd : σ ≤ q.pole-s := by linarith only [hs.2]
  refine ⟨hv.trans l.slow.le,le_of_mul_le_mul_left ?_ (sq_pos_of_pos (hσ.trans_le hd))⟩
  rw [mul_one]
  exact (hf.trans j.pos).trans (pow_le_pow_left₀ hσ.le hd 2)

end FoldExit.Inner
