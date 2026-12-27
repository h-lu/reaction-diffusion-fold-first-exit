module

public import Solution.Span.SpatialGrowth

@[expose] public section

/-! # Bound for the difference of the slow velocities on the two clocks -/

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

def Sustained (p : Model) (r q : Run) (δ s T A : ℝ) :=
  Fields p 2 (ux r q δ s) (vx r q δ s) A ∧ historyX r q δ s T A

lemma Sustained.cut (H : Sustained p r q δ s T A) (ht : t ≤ T) :
    Sustained p r q δ s t A := ⟨H.1,fun _ hu => H.2 _ ⟨hu.1,hu.2.trans ht⟩⟩

lemma Sustained.mono (H : Sustained p r q δ s T A) (ht : A ≤ C) :
    Sustained p r q δ s T C :=
  ⟨H.1.mono ht,fun _ hu => ⟨(H.2 _ hu).1.trans ht,(H.2 _ hu).2.trans ht⟩⟩

def velocities (h : Setup ip B m E b θ I) (a L : ℝ) :=
  ∀ {ε : ℝ} {r q : Run} {δ s T A t : ℝ}, Slab h a ε r q δ s T →
    Sustained p r q δ s T A → t ∈ Icc s T →
    ∀ {V W : X}, lap p (q.v (t+δ)) (V-G p 0 ε (q.u (t+δ)) (q.v (t+δ))) →
      lap p (r.v t) (W-G p 0 ε (r.u t) (r.v t)) → ‖V-W‖ ≤ L*A

lemma velocity_growth (h : Setup ip B m E b θ I) (ha : a ∈ Ioc (0:ℝ) 1) :
    ∃ L > (0:ℝ), velocities h a L := by
  obtain ⟨K,hK,hb⟩ := spatial_growth h ha 2
  obtain ⟨M,hM,hf⟩ := field_pair h ha 0
  refine ⟨K+M,by positivity,?_⟩
  intro ε r q δ s T A t P H ht V W hV hW
  have hv := (hb P H.1 H.2 t ht).slow
  have hg := (hf (P.first _ ht) (P.second _ ht)
    ⟨sob_zero.mpr (H.2 t ht).1,sob_zero.mpr (H.2 t ht).2⟩).slow
  have hd := lap_estimate (j:=0) hv (lap_subtract hV hW)
  have hw := sob_add hd hg
  rw [sub_sub_sub_comm,sub_add_cancel,← add_mul] at hw
  exact hw.norm

end FoldExit.Span
