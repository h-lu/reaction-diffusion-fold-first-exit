module

public import Solution.Quadrature.UniformIntegral

@[expose] public section

/-! # The bounded time coefficient at the moving terminal section -/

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

abbrev travel (z : Test d₀) (k : ℕ) :=
  timeMap (speedAt z k) (curvature z k) (cubicAt z k) (width z k)

lemma travel_pair (J : Bounds d₀) :
    paired Test.rate (fun z : Test d₀ => travel z z.n) (fun z => travel z 0) := by
  have hp := one_pos.trans_le J.one
  have hv := integral_pair J (V := clock) (C := timeDensityCost J.N)
    (by unfold timeDensityCost; positivity)
    (fun z k => (J.density z k).time) (clock_comparison J)
  have hk := curvature_pair J.F d₀
  have hd := width_pair J
  have he := (paired.constant hk.bounds.nn (-1:ℝ)).div (hk.mul hd)
  exact (he.sub (((cubic_pair d₀).div hk.square).mul (logs hd))).add hv

abbrev arrival (Q : Selection h f) (z : Test d₀) (k : ℕ) :=
  timeValue p k (chart ip k) (stage z k) (PoleData.limit Q z k) (width z k)

theorem arrival_pair (J : Bounds d₀) (Q : Selection h f) :
    paired Test.rate (fun z : Test d₀ => arrival Q z z.n) (fun z => arrival Q z 0) :=
  (pole_pair J.F d₀ Q).add (travel_pair J)

lemma arrival_eq (Q : Selection h f) (z : Test d₀) (k : ℕ) :
    (f k z.x).1 = arrival Q z k := by
  rw [(Q.spec k _ z.member).2.2.2]
  rfl

end FoldExit.Quadrature
