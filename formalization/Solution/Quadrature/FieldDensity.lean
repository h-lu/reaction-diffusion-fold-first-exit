module

public import Solution.Quadrature.SourceComparison

@[expose] public section

/-! # Cancellation of the simple pole of the slow-field quadrature -/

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

abbrev field (z : Test d₀) (k : ℕ) :=
  slowDensity (speedAt z k) (slowAt z k) (curvature z k) (tangent z k)

lemma field_identity (u : Step d₀) (k : ℕ) :
    u.x • field u.z k u.x = (leading u k)⁻¹ • divided u k - (curvature u.z k)⁻¹ • tangent u.z k := by
  rw [field,slowDensity,smul_sub,smul_smul,smul_smul,divided,smul_smul,leading]
  have hp := u.pos
  congr 2
  · rw [div_eq_mul_inv,mul_inv,inv_inv]
    field_simp
  rw [mul_inv,mul_left_comm,mul_inv_cancel₀ hp.ne',mul_one]

lemma step_slope (J : Bounds d₀) :
    paired Step.error (fun u : Step d₀ => tangent u.z u.rank) (fun u => tangent u.z 0) := by
  obtain ⟨d⟩ := clocks_exist h
  exact step_fine (test_fine d₀ (d.compare (sample_slope h J.F.op (p.h+1)).1))

lemma field_comparison (J : Bounds d₀) :
    paired Step.error (fun u : Step d₀ => u.x • field u.z u.rank u.x)
      (fun u => u.x • field u.z 0 u.x) := by
  have hv := ((leading_pair J).inv.smul (divided_pair J)).sub
    ((step_curvature J).inv.smul (step_slope J))
  exact hv.congr (fun u => (field_identity u u.rank).symm) (fun u => (field_identity u 0).symm)

abbrev increment (z : Test d₀) (k : ℕ) := accumulated (field z k) (width z k)

lemma field_cost (J : Bounds d₀) : 0 < slowDensityCost J.N J.P J.Q := by
  have := one_pos.trans_le J.one
  have := J.field
  have := J.slope
  unfold slowDensityCost
  positivity

lemma increment_pair (J : Bounds d₀) :
    paired Test.rate (fun z : Test d₀ => increment z z.n) (fun z => increment z 0) :=
  integral_pair J (V := field) (field_cost J)
    (fun z k => (J.density z k).slow) (field_comparison J)

end FoldExit.Quadrature
