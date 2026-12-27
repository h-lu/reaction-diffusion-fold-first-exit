module

public import Solution.Tails.ChordPair

@[expose] public section

/-! # Transferring a local identity to an averaged tail -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Tails
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}


def frozenAt (φ : Reaction) (b : ℝ) (z : ℝ × ℝ) :=
  zeroParam φ z = zeroParam φ (z.1,b)

def perturbed (p : Model) (N : ℕ) (e t : ℝ) := multWeight p N t + |e|

lemma perturbed_pos (p : Model) (N : ℕ) (e : ℝ) (ht : 0 ≤ t) : 0 < perturbed p N e t :=
  add_pos_of_pos_of_nonneg (multWeight_pos p N ht) (abs_nonneg _)

lemma frozen_chord (hL : 0 < p.L) (hφ : regularOn φ R) (hC : 0 ≤ C)
    (hc : embedding p*C ≤ R) (k : ℕ) (ha : 0 ≤ A) : ∃ M ≥ (1:ℝ),
    ∀ {e t b : ℝ} {w y w' y' : X}, PairAt p k R C A e t w y w' y' →
      |b| ≤ C → |b| ≤ A → onSegment p w y w' y' (frozenAt φ b) →
      ∀ N > 0, Sob p k (high N (chord p φ e w y e w' y')) (M*perturbed p N e t) := by
  obtain ⟨K,hk,hb⟩ := change_parameter hL hφ hC hc k ha
  obtain ⟨L,hl,hd⟩ := fast_multiplier hL hφ hC hc k ha
  refine ⟨max K L,hk.trans (le_max_left _ _),?_⟩
  intro e t b w y w' y' h hbc hba he N hn
  refine high_integral (between_cont hL hφ h.start h.finish) ?_
  intro s hs
  obtain ⟨hr,hw,hy⟩ := h.slice hs
  have hh := hb hr.at_zero hr.small hw.base hy
  rw [sub_zero] at hh
  have hf : Range p R C 0 (mix w w' s) (flat b) :=
    ⟨hc,hr.at_zero.small,hr.fast,by rwa [Spectral.norm_flat]⟩
  have hz : react p φ 0 (mix w w' s) (mix y y' s) = react p φ 0 (mix w w' s) (flat b) := by
    refine values_ext hL fun x hx => ?_
    rw [react_value hL hφ hr.at_zero hx,react_value hL hφ hf hx,Spectral.value_flat]
    exact he s hs x hx
  rw [hz] at hh
  have hv := hd hf hw ((sob_flat _ _ _).mono hba) h.time N hn
  have ha' := sob_add (high_bound hh N) hv
  rw [← high_apply,← high_apply,← map_add,sub_add_cancel,high_apply] at ha'
  rw [between,mix_self]
  refine ha'.mono ?_
  rw [perturbed,mul_add,add_comm (K*_)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (multWeight_pos _ _ h.time).le)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

end FoldExit.Tails
