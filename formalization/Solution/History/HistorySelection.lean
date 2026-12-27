module

public import Solution.History.RelativeClock

@[expose] public section

/-! # Outgoing trajectories selected directly from the expansion -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.History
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
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ} {rank : ι → ℕ}
open FoldExit.ExitData FoldExit.AiryPole
open FoldExit.PoleData
variable {D₁ D₂ : ℝ → ℝ}
variable {J : Quadrature.Bounds d₀}
variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {f₁ f₂ : ℝ → W₀}
open FoldExit.Quadrature
variable {o : ℝ → ℝ} {Z₀ : ℝ → ℝ → X} {z₀ : Test d₀}
open FoldExit.Outgoing

structure Tracks (d₀ : RangeData h) (f : ℕ → Input → Exit) where
  position : Test d₀ → ℕ → ℝ → ℝ
  impulse : Test d₀ → ℕ → ℝ → ℝ → X
  orbit : ∀ z k, Orbit p k (chart ip k) (stage z k) B (position z k)
  evolves : ∀ z k, ∀ s ≤ 0, Evolves p k (sectionLinear ip.rp.fc k (stage z k) (position z k))
    s (drift p k (chart ip k) (stage z k) (position z k s)) (impulse z k s)
  integral : ∀ z k, IntegrableOn (fun t => impulse z k t 0) (Iic 0)
  value : ∀ z k, (f k z.x).2.2 = sectionD (chart ip k) (stage z k) B (f k z.x).2.1 +
    ∫ t in Iic 0, impulse z k t 0

lemma tracks_exist (d₀ : RangeData h) (hf : expansion p B m standardAiry f E') :
    Nonempty (Tracks d₀ f) := by
  obtain ⟨_,_,_,_,hw⟩ := hf
  have ha (z : Test d₀) (k : ℕ) :
      fastCorrection p k (chart ip k) (stage z k) B (f k z.x).2.1 (f k z.x).2.2 := by
    obtain ⟨_,_,_,_,_,hv⟩ := (hw k z.x z.member).2.2.1
    rw [h.H.graph] at hv
    exact hv
  unfold fastCorrection at ha
  choose o ho using ha
  choose Y hY using fun z k => (ho z k).2.2.2
  exact ⟨⟨o,Y,fun z k => ⟨(ho z k).1,(ho z k).2.1,(ho z k).2.2.1⟩,
    fun z k s hs => ((hY z k).1 s hs).1,fun z k => (hY z k).2.1,fun z k => (hY z k).2.2⟩⟩

variable (D : Tracks d₀ f)

abbrev Tracks.op (z : Test d₀) (k : ℕ) :=
  sectionLinear ip.rp.fc k (stage z k) (D.position z k)

abbrev Tracks.force (z : Test d₀) (k : ℕ) :=
  sectionForce p k (chart ip k) (stage z k) (D.position z k)

lemma on_section (z : Test d₀) (k : ℕ) : SectionPath ip.rp.fc k (stage z k) B := by
  have hc := h.H.charts k
  rw [h.H.graph] at hc
  exact section_path hc (input_red h.H k z.member).red

lemma Tracks.flow (z : Test d₀) (k : ℕ) : StableFlow p k (D.op z k) :=
  (on_section z k).flow (D.orbit z k).continuous (D.orbit z k).maps

lemma Tracks.zero (z : Test d₀) (k : ℕ) (ht : t ≤ 0) : avg (D.force z k t) = 0 :=
  ((on_section z k).drift_space ((D.orbit z k).maps ht)).2

lemma Tracks.frame (J : Bounds d₀) (z : Test d₀) (k : ℕ) (ht : t ≤ 0) :
    Frame ip k (stage z k) (D.position z k t) := by
  have hv := J.frames z k _ (Ioc_subset_Icc_self ((D.orbit z k).gap ht))
  rw [mean,add_sub_cancel] at hv
  exact hv

end FoldExit.History
