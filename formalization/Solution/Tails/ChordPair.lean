module

public import Solution.Tails.FastMultiplier

@[expose] public section

/-! # Two admissible profiles and their interpolants -/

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


structure PairAt (p : Model) (k : ℕ) (R C A e t : ℝ) (w y w' y' : X) : Prop where
  time : 0 ≤ t
  start : Range p R C e w y
  finish : Range p R C e w' y'
  first : FastData p k w t A
  second : FastData p k w' t A
  firstV : Sob p k y A
  secondV : Sob p k y' A

lemma mix_self (e s : ℝ) : mix e e s = e := by simp only [mix,smul_eq_mul]; ring

lemma PairAt.slice (h : PairAt p k R C A e t w y w' y') (hs : s ∈ Icc (0:ℝ) 1) :
    Range p R C e (mix w w' s) (mix y y' s) ∧ FastData p k (mix w w' s) t A ∧
      Sob p k (mix y y' s) A := by
  have hr := h.start.mix h.finish hs
  rw [mix_self] at hr
  exact ⟨hr,mix_fast h.first h.second hs,mix_sob h.firstV h.secondV hs⟩

lemma Range.at_zero (h : Range p R C e w y) : Range p R C 0 w y :=
  ⟨h.cover,(abs_zero.trans_le ((abs_nonneg _).trans h.small)),h.fast,h.slow⟩

lemma high_integral (hc : ContinuousOn u (Icc (0:ℝ) 1))
    (hb : ∀ s ∈ Icc (0:ℝ) 1, Sob p k (high N (u s)) A) :
    Sob p k (high N (∫ s in (0:ℝ)..1, u s)) A := by
  rw [← high_apply,← (highMap N).intervalIntegral_comp_comm (hc.intervalIntegrable_of_Icc zero_le_one)]
  refine sob_integral ((highMap N).continuous.comp_continuousOn hc) ?_
  intro s hs
  rw [high_apply]
  exact hb _ hs

lemma sob_sub_integral (hc : ContinuousOn u (Icc (0:ℝ) 1)) (hb : ∀ s ∈ Icc (0:ℝ) 1,
    Sob p k (u s-w) A) : Sob p k ((∫ s in (0:ℝ)..1, u s) - w) A := by
  have hi := sob_integral (u:=fun s => u s - w) (hc.sub continuousOn_const) hb
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable_of_Icc zero_le_one)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,one_smul] at hi
  exact hi

def onSegment (p : Model) (w y w' y' : X) (P : ℝ × ℝ → Prop) :=
  ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ domK p, P (value p (mix w w' s) x,value p (mix y y' s) x)

def zeroParam (φ : Reaction) (z : ℝ × ℝ) := φ (z.1,z.2,0)

lemma constant_chord (hL : 0 < p.L) (hφ : regularOn φ R) (hC : 0 ≤ C)
    (hc : embedding p*C ≤ R) (k : ℕ) (ha : 0 ≤ A) : ∃ M ≥ (1:ℝ),
    ∀ {e t b : ℝ} {w y w' y' : X}, PairAt p k R C A e t w y w' y' →
      onSegment p w y w' y' (fun z => zeroParam φ z = b) →
      Sob p k (chord p φ e w y e w' y' - flat b) (M*|e|) := by
  obtain ⟨M,hm,hb⟩ := change_parameter hL hφ hC hc k ha
  refine ⟨M,hm,?_⟩
  intro e t b w y w' y' h he
  refine sob_sub_integral (between_cont hL hφ h.start h.finish) ?_
  intro s hs
  obtain ⟨hr,hw,hy⟩ := h.slice hs
  have hh := hb hr.at_zero hr.small hw.base hy
  have hz : react p φ 0 (mix w w' s) (mix y y' s) = flat b := by
    refine values_ext hL fun x hx => ?_
    rw [react_value hL hφ hr.at_zero hx,Spectral.value_flat]
    exact he s hs x hx
  rw [sub_zero,hz] at hh
  rw [between,mix_self]
  exact hh

end FoldExit.Tails
