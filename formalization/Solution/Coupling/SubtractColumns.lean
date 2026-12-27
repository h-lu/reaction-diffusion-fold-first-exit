module

public import Solution.Coupling.ColumnContinuity

@[expose] public section

/-! # Separating the nonlinear source error from the linear trial defect -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Coupling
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
variable {P : Layer p} {layers : ℕ → Layer p} {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}
variable {H : Columns} {B₁ B₂ : ℝ → X →L[ℝ] X} {hl : 0 < p.L}

def remainF (hl : 0 < p.L) (m : Family) (x y : Input) (ε t : ℝ) :=
  df p m x y ε t - (actual p ε (m.run 0 ε x) t).top hl
    (Injection.du m x y ε t) (Injection.dv m x y ε t)

def remainG (hl : 0 < p.L) (m : Family) (x y : Input) (ε t : ℝ) :=
  dg p m x y ε t - (actual p ε (m.run 0 ε x) t).bottom hl
    (Injection.du m x y ε t) (Injection.dv m x y ε t)

def missF (hl : 0 < p.L) (D : Trial p ε T w) (r : Run) (t : ℝ) :=
  (actual p ε r t).top hl (D.ξ t) (D.η t) - D.f t

def missG (hl : 0 < p.L) (D : Trial p ε T w) (r : Run) (t : ℝ) :=
  (actual p ε r t).bottom hl (D.ξ t) (D.η t) - D.g t

def difference (σ : ℝ) (u v : ℝ → X) (t : ℝ) := σ⁻¹ • u t - v t

lemma cancel_columns (A B : X →L[ℝ] X) (σ : ℝ) (f g u v ξ η a b : X) :
    σ⁻¹ • f - g - (A a + b) =
      (A (σ⁻¹ • u - ξ - a) + B (σ⁻¹ • v - η)) +
        (σ⁻¹ • (f - (A u + B v)) - b) + (A ξ + B η - g) := by
  simp only [map_sub,map_smul,smul_sub,smul_add]
  abel

lemma fast_identity (hl : 0 < p.L) (D : Trial p ε T w) (m : Family) (x y : Input)
    (σ : ℝ) (P : Layer p) (f : ℝ → X) (t : ℝ)
    (hf : P.drive t = (actual p ε (m.run 0 ε x) t).first hl (P.flow t) + f t) :
    forceGap P D m x y σ t = (actual p ε (m.run 0 ε x) t).top hl
      (fastGap P D m x y σ t) (D.errV m x y σ t) +
      difference σ (remainF hl m x y ε) f t + missF hl D (m.run 0 ε x) t := by
  rw [forceGap,hf]
  exact cancel_columns _ _ σ (df p m x y ε t) (D.f t)
    (Injection.du m x y ε t) (Injection.dv m x y ε t) (D.ξ t) (D.η t) (P.flow t) (f t)

lemma slow_identity (hl : 0 < p.L) (D : Trial p ε T w) (m : Family) (x y : Input)
    (σ : ℝ) (P : Layer p) (g : ℝ → X) (t : ℝ)
    (hg : P.deposit t = g t + (actual p ε (m.run 0 ε x) t).third hl (P.flow t)) :
    driftGap P D m x y σ t = (actual p ε (m.run 0 ε x) t).bottom hl
      (fastGap P D m x y σ t) (D.errV m x y σ t) +
      difference σ (remainG hl m x y ε) g t + missG hl D (m.run 0 ε x) t := by
  rw [driftGap,hg,add_comm (g t)]
  exact cancel_columns _ _ σ (dg p m x y ε t) (D.g t)
    (Injection.du m x y ε t) (Injection.dv m x y ε t) (D.ξ t) (D.η t) (P.flow t) (g t)

end FoldExit.Coupling
