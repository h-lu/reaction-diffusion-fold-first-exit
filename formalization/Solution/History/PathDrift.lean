module

public import Solution.History.PathCoefficients

@[expose] public section

/-! # Stability of the drift force with the contact diffusion term retained -/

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
variable {D₀' : Tracks d₀ f}
variable (D : Tracks d₀ f)

abbrev baseSource (z : Test d₀) (k : ℕ) := slow p k (chart ip k) (stage z k).v

lemma at_mean (z : Test d₀) (k : ℕ) :
    source p k (chart ip k) (mean z k) (stage z k).v = baseSource z k := by
  have hv := slow_zero z k
  rw [Quadrature.slowAt,frozenDiff,add_zero] at hv
  exact sub_eq_zero.mp hv

lemma base_pair (J : Bounds d₀) :
    SmoothPair p Test.rate (fun z : Test d₀ => baseSource z z.n) (fun z => baseSource z 0) := by
  have hr (z : Test d₀) (k) : Frame ip k (stage z k) (mean z k) := by
    simpa only [add_zero] using J.frames z k 0 (left_mem_Icc.mpr (J.positive z k).le)
  exact (graph_source_pair h.W.region (test_inputs d₀) (test_floor d₀)
    (fun z => face_range h.W.region (hr z z.n)) (fun z => face_range h.W.region (hr z 0))).congr
    (fun z => at_mean z z.n) (fun z => at_mean z 0)

abbrev velocity (i : Past d₀) (k : ℕ) :=
  (stage i.z k).V - baseSource i.z k + source p k (chart ip k) (i.height D k) (i.state k)

lemma past_smooth (hu : SmoothPair p Test.rate U₁ U₂) :
    SmoothPair p Past.cost (fun i : Past d₀ => U₁ i.z) (fun i => U₂ i.z) :=
  ⟨past_pair hu.pair,restrict_regular hu.full Past.z⟩

lemma velocity_pair (J : Bounds d₀) :
    SmoothPair p Past.cost (fun i : Past d₀ => velocity D i i.rank) (fun i => velocity D i 0) := by
  have hv : SmoothPair p Test.rate (fun z : Test d₀ => (stage z z.n).V)
      (fun z => (stage z 0).V) := ⟨(test_velocities d₀).1,(test_velocities d₀).2⟩
  exact (past_smooth (hv.sub (base_pair J))).add (graph_source_pair h.W.region
    (past_inputs D J) (past_floor d₀) (fun i => in_range D i J i.rank)
    (fun i => in_range D i J 0))

lemma force_pair (J : Bounds d₀) :
    SmoothPair p Past.cost (fun i : Past d₀ => D.force i.z i.rank i.t)
      (fun i => D.force i.z 0 i.t) := by
  have hv := velocity_pair D J
  have hu := param_pair D J
  exact (hu.sub ((path_tangent D J).smul hu.avg)).sub
    (action_pair ip.rp.fc (past_inputs D J) (past_floor d₀) hv.pair hv.full)

end FoldExit.History
