module

public import Solution.ExitData.ProjectedApproximation

@[expose] public section

/-! # Fast fluctuation derivative and terminal section -/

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
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ} {rank : ι → ℕ}

lemma action_pair (fc : FoldChartParams p) (hi : Inputs fc.fb.gp s₀ c₁ c₂ V₁ V₂)
    (hs : CoeffError.floor p rank s₀ l) (hd : paired s₀ Y₁ Y₂) (hr : regularFamily p Y₂) :
    SmoothPair p s₀ (fun i => action fc (rank i) (c₁ i) (V₁ i) (Y₁ i))
      (fun i => action fc 0 (c₂ i) (V₂ i) (Y₂ i)) := by
  refine ⟨?_,action_regular fc hi.right hi.full hr c₂⟩
  have he := hi.along hs (surface_control fc.fb.hL fc.fb.gp)
    (surface_comparison fc.fb.hL fc.fb.gp) hd hr
  exact he.congr (fun i => (action_eq fc _ _ (hist_mem.mp (hi.domain i).1) _).symm)
    (fun i => (action_eq fc _ _ (hist_mem.mp (hi.domain i).2) _).symm)

abbrev terminalAction (z : Test d₀) (k : ℕ) :=
  action ip.rp.fc k (mean z k) (stage z k).v (stage z k).V

lemma terminal_pair (d₀ : RangeData h) :
    SmoothPair p Test.rate (fun z : Test d₀ => terminalAction z z.n)
      (fun z => terminalAction z 0) :=
  action_pair ip.rp.fc (test_inputs d₀) (test_floor d₀) (test_velocities d₀).1 (test_velocities d₀).2

lemma section_pair (hv : SmoothPair p Test.rate U₁ U₂) :
    SmoothPair p Test.rate
      (fun z : Test d₀ => sectionD (chart ip z.n) (stage z z.n) B (U₁ z))
      (fun z => sectionD (chart ip 0) (stage z 0) B (U₂ z)) :=
  action_pair ip.rp.fc ((test_inputs d₀).shift B.ρ) (test_floor d₀) hv.pair hv.full

end FoldExit.ExitData
