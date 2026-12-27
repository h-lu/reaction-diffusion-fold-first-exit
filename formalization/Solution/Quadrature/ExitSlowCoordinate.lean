module

public import Solution.Quadrature.FieldDensity

@[expose] public section

/-! # Comparison of the slow coordinate of the chosen third coefficient -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Quadrature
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
variable {J : Bounds d₀}
variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {f₁ f₂ : ℝ → W₀}

abbrev terminal (Q : Selection h f) (z : Test d₀) (k : ℕ) :=
  slowValue p k (chart ip k) (stage z k) (star Q z.toTrial k) (PoleData.limit Q z k) (width z k)

lemma terminal_eq (Q : Selection h f) (z : Test d₀) (k : ℕ) :
    (f k z.x).2.1 = terminal Q z k := by
  rw [(Q.spec k _ z.member).2.2.2]
  rfl

abbrev endShift (z : Test d₀) (k : ℕ) :=
  (Real.log (width z k)/curvature z k) • tangent z k

lemma shift_pair (J : Bounds d₀) :
    SmoothPair p Test.rate (fun z : Test d₀ => endShift z z.n) (fun z => endShift z 0) := by
  have hp : SmoothPair p Test.rate (fun z : Test d₀ => tangent z z.n)
      (fun z => tangent z 0) := ⟨(test_slope J.F d₀).1,(test_slope J.F d₀).2⟩
  exact hp.smul ((logs (width_pair J)).div (curvature_pair J.F d₀))

theorem terminal_pair (J : Bounds d₀) (Q : Selection h f) :
    paired Test.rate (fun z : Test d₀ => terminal Q z z.n) (fun z => terminal Q z 0) :=
  ((arrival_pair J Q).smul (test_velocities d₀).1).add
    ((entry_pair J.F d₀ Q).pair.add ((shift_pair J).pair.add (increment_pair J)))

end FoldExit.Quadrature
