module

public import Solution.Quadrature.SpeedDerivatives

@[expose] public section

/-! # Comparison after subtracting the quadratic term at each fold -/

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

lemma Jet3.restrict {f f₁ f₂ f₃ : ℝ → ℝ} (hj : Jet3 f t a f₁ f₂ f₃) (hs : s ≤ t) :
    Jet3 f s a f₁ f₂ f₃ :=
  ⟨hj.zero,hj.first,hj.second,fun x hx => hj.slope x (Icc_subset_Icc_right hs hx),
    fun x hx => hj.change x (Icc_subset_Icc_right hs hx),
    fun x hx => hj.rate x (Icc_subset_Icc_right hs hx)⟩

lemma third_pair (J : Bounds d₀) :
    paired Point.precision (fun u : Point d₀ => third u.z u.rank u.x)
      (fun u => third u.z 0 u.x) := by
  have hf := extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  have hp := precise_three (extended_comparison ip.rp.fc.fb.hL ip.rp.fc.fb.gp) hf
  exact (point_inputs J).value (point_floor d₀) one_pos hf.vary_step.vary_step.vary_step
    (variation_bound hf.vary_step.vary_step) hp.2.2

abbrev rem (z : Test d₀) (k : ℕ) (x : ℝ) := speedAt z k x-curvature z k*x^2

theorem remainder_bound (J : Bounds d₀) :
    ∃ K > (0:ℝ), ∀ z : Test d₀, ∀ x ∈ Icc 0 (common z),
      ‖rem z z.n x-rem z 0 x‖ ≤ K*z.precision*x^3 := by
  obtain ⟨K,hK,hb⟩ := third_pair J
  refine ⟨K,hK,?_⟩
  intro z
  exact compare_jets ((speed_jet J z z.n).restrict (common_le z (Or.inl rfl)))
    ((speed_jet J z 0).restrict (common_le z (Or.inr rfl)))
    (mul_pos hK (fine_pos p z.n)).le (fun x hx => (hb ⟨z,x,hx⟩).2.2)

end FoldExit.Quadrature
