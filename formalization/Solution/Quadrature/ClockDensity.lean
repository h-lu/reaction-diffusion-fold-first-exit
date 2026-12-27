module

public import Solution.Quadrature.DividedSpeed

@[expose] public section

/-! # Cancellation in the frozen time integral -/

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

abbrev clock (z : Test d₀) (k : ℕ) := timeDensity (speedAt z k) (curvature z k) (cubicAt z k)

lemma clock_identity (J : Bounds d₀) (u : Step d₀) (hk : u.z.active k) :
    u.x*clock u.z k u.x =
      cubicAt u.z k/(curvature u.z k)^2 - quotient u k/(curvature u.z k*leading u k) := by
  have hx := u.pos
  have hg := J.density u.z k
  have ha := hg.kpos
  have hv : 0 < speedAt u.z k u.x :=
    (by positivity : 0 < u.x^2/8).trans_le (hg.lower _ (u.region hk))
  unfold clock timeDensity quotient rem leading
  field_simp
  ring

lemma clock_comparison (J : Bounds d₀) :
    paired Step.error (fun u : Step d₀ => u.x*clock u.z u.rank u.x)
      (fun u => u.x*clock u.z 0 u.x) := by
  have hk := step_curvature J
  have hr := ((step_cubic d₀).div hk.square).sub ((quotient_pair J).div (hk.mul (leading_pair J)))
  exact hr.congr (fun u => (clock_identity J u (Or.inl rfl)).symm)
    (fun u => (clock_identity J u (Or.inr rfl)).symm)

end FoldExit.Quadrature
