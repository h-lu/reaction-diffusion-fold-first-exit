module

public import Solution.Background.UniformShift

@[expose] public section

/-! # The integrated response is mean free -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Background
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.LocalFlow FoldExit.Tails FoldExit.Dual FoldExit.Leakage
open FoldExit.Span FoldExit.Shift FoldExit.Sensitivity FoldExit.Injection
open FoldExit.Deep FoldExit.Kick FoldExit.Kernel FoldExit.Convolution MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {W : Sensitivity.Domain ip B m} {r : Run}
  {u v w z u₀ v₀ : X} {U V f g : ℝ → X} {R S : ℝ → ℝ}
  {e l h₁ : ℕ → ℝ} {ys : ℕ → Input} {N : ℕ → ℕ} {fast : Bool}
  {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X}
  {P₁ P₂ : ℕ → ℝ → X →L[ℝ] X}
variable {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}
variable {hl : 0 < p.L}
open FoldExit.Coupling FoldExit.FirstVariation FoldExit.SmoothInput
variable {φ : Reaction} {lam : Option ℝ} {r₀ : ℝ} {ts : ℕ → ℝ}
variable {φ₀ : ℕ → ℕ}

lemma fixed_integral (h : ∀ s, f s = QCLM (f s)) :
    (∫ s in Ioi (0:ℝ), f s) = QCLM (∫ s in Ioi (0:ℝ), f s) := by
  by_cases hi : IntegrableOn f (Ioi (0:ℝ))
  · rw [← QCLM.integral_comp_comm hi]
    exact integral_congr_ae (Eventually.of_forall h)
  rw [integral_undef hi,map_zero]

lemma fixed_Q (w : X) : QCLM w = QCLM (QCLM w) := by
  simp only [QCLM_eq_Q,Q_idem]

def direction (hl : 0 < p.L) (m : Family) (x : Input) (lam : Option ℝ) (f g : ℝ → X) :=
  total p (potential hl m x lam) (observer hl m x lam) f g

lemma fixed_direction (hl : 0 < p.L) (m : Family) (x : Input) (lam : Option ℝ)
    (f : ℝ → X) (hg : ∀ s, g s = QCLM (g s)) :
    direction hl m x lam f g = QCLM (direction hl m x lam f g) := by
  apply fixed_integral
  intro s
  rw [limitValue,map_add]
  refine congrArg₂ (· + ·) (hg s) (fixed_integral ?_)
  intro t
  exact fixed_Q _

end FoldExit.Background
