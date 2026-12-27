module

public import Solution.Smoothing.SmoothRegion

@[expose] public section

/-! # Tame estimates for each projected reaction at positive parameter -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Smoothing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}

structure Fields (p : Model) (k : ℕ) (w y : X) (C : ℝ) : Prop where
  fast : Sob p k w C
  slow : Sob p k y C

lemma Fields.mono (h : Fields p k w y C) (hc : C ≤ K) : Fields p k w y K :=
  ⟨h.fast.mono hc,h.slow.mono hc⟩

lemma Fields.drop (h : Fields p k w y C) (hi : i ≤ k) : Fields p i w y C :=
  ⟨h.fast.drop hi,h.slow.drop hi⟩

def sourceControl (ip : IncomingParams p) (R : ℝ) (k : ℕ) (L : ℝ) :=
  ∀ n, ∀ {e C : ℝ} {w y : X}, |e| ≤ R → ‖w‖ ≤ ip.R_inc → ‖y‖ ≤ ip.R_inc →
    Fields p k w y C → Fields p k (F p n e w y) (G p n e w y) (L*(1+C))

theorem Region.source (H : Region ip R) (k : ℕ) :
    ∃ L > (0:ℝ), sourceControl ip R k L := by
  have hL := ip.rp.fc.fb.hL
  obtain ⟨a,ha,hf⟩ := tame_reaction hL H.fast k ip.hR_inc_pos.le H.cover
  obtain ⟨b,hb,hg⟩ := tame_reaction hL H.slow k ip.hR_inc_pos.le H.cover
  refine ⟨max a (1+b),one_pos.trans_le (ha.trans (le_max_left _ _)),?_⟩
  intro n e C w y he hw hy h
  have hc := h.fast.nn
  refine ⟨(sob_proj (hf he hw hy h.fast h.slow) n).mono
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),?_⟩
  have h₁ := sob_proj (sob_Q (hg he hw hy h.fast h.slow)) n
  refine (sob_add (sob_flat p k (-1)) h₁).mono (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  rw [abs_neg,abs_one]
  linarith only [hc]

lemma source_at (h : Entry S J q₀ n e x z r) (hR : e ≤ R)
    (hl : sourceControl ip R k L) (ht : t ∈ Icc 0 r.t)
    (hu : Fields p k (r.u t) (r.v t) C) :
    Fields p k (F p n e (r.u t) (r.v t)) (G p n e (r.u t) (r.v t)) (L*(1+C)) := by
  obtain ⟨h₁,h₂⟩ := h.small_fields t ht
  exact hl n (by rwa [abs_of_pos h.he.1]) h₁.le h₂.le hu

lemma continuous_source (h : Entry S J q₀ n e x z r) :
    ContinuousOn (fun t => F p n e (r.u t) (r.v t)) (Icc 0 r.t) ∧
    ContinuousOn (fun t => e • G p n e (r.u t) (r.v t)) (Icc 0 r.t) := by
  obtain ⟨hu,hv⟩ := h.stopped.mild le_rfl
  obtain ⟨T,hT,hf,_⟩ := h.stopped.extend
  have hs := fun t (ht : t ∈ Icc 0 r.t) => hf t ⟨ht.1,ht.2.trans hT.le⟩
  exact ⟨fast_continuous ip.rp.fc.fb.hL _ hu.2.1 hv.2.1 hs,
    slow_continuous ip.rp.fc.fb.hL _ hu.2.1 hv.2.1 hs⟩

end FoldExit.Smoothing
