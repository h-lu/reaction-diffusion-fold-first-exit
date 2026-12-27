module

public import Solution.Span.TranslatedMild

@[expose] public section

/-! # Two full solutions on a common physical interval with a constant time offset -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Span
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f g : ℝ → X}

structure Visit (h : Setup ip B m E b θ I) (a ε : ℝ) (r : Run) (t : ℝ) : Prop where
  data : ∃ x ∈ ball p B, m.run 0 ε x = r
  param : ε ∈ Ioo 0 E
  clock : t ∈ Icc 0 r.t
  late : a ≤ ε*t

structure Slab (h : Setup ip B m E b θ I) (a ε : ℝ) (r q : Run) (δ s T : ℝ) : Prop where
  order : s ≤ T
  first : ∀ t ∈ Icc s T, Visit h a ε r t
  second : ∀ t ∈ Icc s T, Visit h a ε q (t+δ)

lemma Slab.eps (P : Slab h a ε r q δ s T) : 0 < ε :=
  (P.first _ (left_mem_Icc.mpr P.order)).param.1

lemma Slab.cut (P : Slab h a ε r q δ s T) (ht : t ∈ Icc s T) : Slab h a ε r q δ s t :=
  ⟨ht.1,fun _ hu => P.first _ ⟨hu.1,hu.2.trans ht.2⟩,
    fun _ hu => P.second _ ⟨hu.1,hu.2.trans ht.2⟩⟩

def ux (r q : Run) (δ t : ℝ) := q.u (t+δ)-r.u t
def vx (r q : Run) (δ t : ℝ) := q.v (t+δ)-r.v t
def fx (p : Model) (ε : ℝ) (r q : Run) (δ t : ℝ) :=
  F p 0 ε (q.u (t+δ)) (q.v (t+δ))-F p 0 ε (r.u t) (r.v t)
def gx (p : Model) (ε : ℝ) (r q : Run) (δ t : ℝ) :=
  G p 0 ε (q.u (t+δ)) (q.v (t+δ))-G p 0 ε (r.u t) (r.v t)

lemma component_pair (hD : 0 ≤ D) (hs : 0 ≤ s) (hd : 0 ≤ s+δ) (ht : s ≤ T)
    (hu : mild p 0 D 0 (Icc 0 T) u₀ f U) (hv : mild p 0 D 0 (Icc 0 (T+δ)) v₀ g V)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 (T+δ))) :
    mild p 0 D s (Icc s T) (V (s+δ)-U s) (fun t => g (t+δ)-f t)
      (fun t => V (t+δ)-U t) ∧ ContinuousOn (fun t => g (t+δ)-f t) (Icc s T) := by
  have hj : MapsTo (fun t => t+δ) (Icc s T) (Icc 0 (T+δ)) :=
    fun _ ht => ⟨hd.trans (add_le_add_left ht.1 _),add_le_add_left ht.2 _⟩
  exact ⟨mild_difference hD (translate_closed hD hd ht hv) (mild_restrict_right hD hs ht hu),
    (hg.comp (continuousOn_id.add continuousOn_const) hj).sub (hf.mono (Icc_subset_Icc_left hs))⟩

lemma Visit.equation (q : Visit h a ε r t) :
    ∃ x, Entry h.S h.J h.q₀ 0 ε x (contact p 0 m x) r := by
  obtain ⟨x,hx,rfl⟩ := q.data
  exact ⟨_,h.H.entry 0 x hx ε q.param⟩

lemma Slab.mild (P : Slab h a ε r q δ s T) :
    FoldExit.mild p 0 1 s (Icc s T) (ux r q δ s) (fx p ε r q δ) (ux r q δ) ∧
    FoldExit.mild p 0 ε s (Icc s T) (vx r q δ s) (fun t => ε • gx p ε r q δ t) (vx r q δ) ∧
    ContinuousOn (fx p ε r q δ) (Icc s T) ∧ ContinuousOn (fun t => ε • gx p ε r q δ t) (Icc s T) := by
  have hp := P.first _ (right_mem_Icc.mpr P.order)
  have hq := P.second _ (right_mem_Icc.mpr P.order)
  obtain ⟨_,X⟩ := hp.equation
  obtain ⟨_,Y'⟩ := hq.equation
  have hs := (P.first _ (left_mem_Icc.mpr P.order)).clock.1
  have hd := (P.second _ (left_mem_Icc.mpr P.order)).clock.1
  obtain ⟨h₁,h₂⟩ := X.stopped.mild hp.clock.2
  obtain ⟨h₃,h₄⟩ := Y'.stopped.mild hq.clock.2
  have hi := Icc_subset_Icc (le_refl (0:ℝ)) hp.clock.2
  have hj := Icc_subset_Icc (le_refl (0:ℝ)) hq.clock.2
  have hf := component_pair zero_le_one hs hd P.order h₁ h₃
    ((continuous_source X).1.mono hi) ((continuous_source Y').1.mono hj)
  have hg := component_pair P.eps.le hs hd P.order h₂ h₄
    ((continuous_source X).2.mono hi) ((continuous_source Y').2.mono hj)
  simp only [gx,smul_sub]
  exact ⟨hf.1,hg.1,hf.2,hg.2⟩

end FoldExit.Span
