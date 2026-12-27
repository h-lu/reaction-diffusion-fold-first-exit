module

public import Solution.FiniteValue.StarRegularity

@[expose] public section

/-! # Bounds for graph inputs on the comparison range -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ExitData
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}

abbrev stage (z : Test d₀) (k : ℕ) := z.toTrial.z k
abbrev chart (ip : IncomingParams p) (k : ℕ) := buildChart ip.rp.fc k
abbrev basePoint (z : Test d₀) (k : ℕ) := SmoothGraph.base ip.rp.fc k (stage z k)
abbrev mean (z : Test d₀) (k : ℕ) := meanAt ip k (stage z k)

lemma base_domain (z : Test d₀) (k : ℕ) : basePoint z k ∈ Inner.domain ip.rp.fc.fb.gp :=
  (tangents h k z.member).domain

lemma test_floor (d₀ : RangeData h) : CoeffError.floor p (fun z : Test d₀ => z.n) Test.rate p.h :=
  fun _ => le_rfl

lemma test_pos (z : Test d₀) : 0 < z.rate := scale_pos _ _

lemma test_compare (d₀ : RangeData h) {u v : Trial h → D'}
    (hu : paired Trial.precision u v) :
    paired Test.rate (fun z : Test d₀ => u z.toTrial) (fun z => v z.toTrial) :=
  restrict_pair hu Test.toTrial one_pos fun z => by rw [one_mul]; exact fine_le _ _

lemma test_inputs (d₀ : RangeData h) :
    Inputs ip.rp.fc.fb.gp Test.rate (fun z : Test d₀ => mean z z.n) (fun z => mean z 0)
      (fun z => (stage z z.n).v) (fun z => (stage z 0).v) := by
  obtain ⟨d⟩ := clocks_exist h
  have ht := sample_inputs h (p.h+1)
  exact ⟨test_compare d₀ (d.compare ht.close),
    fun z => ht.left (d.sample z.toTrial),fun z => ht.right (d.sample z.toTrial),
    restrict_regular ht.full (fun z : Test d₀ => d.sample z.toTrial)⟩

lemma test_velocities (d₀ : RangeData h) :
    paired Test.rate (fun z : Test d₀ => (stage z z.n).V) (fun z => (stage z 0).V) ∧
    regularFamily p (fun z : Test d₀ => (stage z 0).V) := by
  obtain ⟨d⟩ := clocks_exist h
  obtain ⟨hv,hr⟩ := sample_velocities h (p.h+1)
  exact ⟨test_compare d₀ (d.compare hv),restrict_regular hr (fun z : Test d₀ => d.sample z.toTrial)⟩

lemma test_slope (F : Upper.Context h) (d₀ : RangeData h) :
    paired Test.rate (fun z : Test d₀ => slopeAt ip z.n (stage z z.n))
      (fun z => slopeAt ip 0 (stage z 0)) ∧
    regularFamily p (fun z : Test d₀ => slopeAt ip 0 (stage z 0)) := by
  obtain ⟨d⟩ := clocks_exist h
  obtain ⟨hv,hr⟩ := sample_slope h F.op (p.h+1)
  exact ⟨test_compare d₀ (d.compare hv),restrict_regular hr (fun z : Test d₀ => d.sample z.toTrial)⟩

lemma test_Av (hd : paired Test.rate U₁ U₂) (hr : regularFamily p U₂) :
    paired Test.rate (fun z : Test d₀ => Av p z.n (chart ip z.n) (stage z z.n) (U₁ z))
      (fun z => Av p 0 (chart ip 0) (stage z 0) (U₂ z)) := by
  have hp := (test_inputs d₀).along (test_floor d₀)
    (extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp)
    (extended_comparison ip.rp.fc.fb.hL ip.rp.fc.fb.gp) hd hr
  exact hp.congr (fun z => (velocity_direction (base_domain z z.n) _).symm)
    (fun z => (velocity_direction (base_domain z 0) _).symm)

end FoldExit.ExitData
