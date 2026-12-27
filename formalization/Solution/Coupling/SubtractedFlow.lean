module

public import Solution.Coupling.LayerMass

@[expose] public section

/-! # Subtracting the fast response and a slow trial from a normalized chord -/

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

def fastGap (P : Layer p) (D : Trial p ε T w) (m : Family) (x y : Input) (σ t : ℝ) :=
  D.errU m x y σ t - P.flow t

def forceGap (P : Layer p) (D : Trial p ε T w) (m : Family) (x y : Input) (σ t : ℝ) :=
  D.errF m x y σ t - P.drive t

def driftGap (P : Layer p) (D : Trial p ε T w) (m : Family) (x y : Input) (σ t : ℝ) :=
  σ⁻¹ • dg p m x y ε t - D.g t - P.deposit t

def fastInit (p : Model) (D : Trial p ε T w) (x y : Input) (σ : ℝ) :=
  σ⁻¹ • initialU p x y - D.ξ 0

lemma fast_eq (H : Motion h x y ε T) (ha : Admissible P T) (D : Trial p ε T w) (σ : ℝ) :
    mild p 0 1 0 (Icc 0 T) (fastInit p D x y σ) (forceGap P D m x y σ) (fastGap P D m x y σ) ∧
      ContinuousOn (forceGap P D m x y σ) (Icc 0 T) := by
  have h₁ := Incoming.mild_sub (Incoming.mild_sub (mild_scalar σ⁻¹
    (Regularize.actual_mild H).1) D.fast) ha.fast
  rw [sub_zero] at h₁
  exact ⟨h₁,((H.free.2.2.const_smul σ⁻¹).sub D.contF).sub ha.drive.continuousOn⟩

lemma slow_cont (H : Motion h x y ε T) (ha : Admissible P T) (D : Trial p ε T w) (σ : ℝ) :
    ContinuousOn (driftGap P D m x y σ) (Icc 0 T) :=
  (((slow_source_cont H).const_smul σ⁻¹).sub D.contG).sub ha.deposit.continuousOn

lemma slow_eq (H : Motion h x y ε T) (ha : Admissible P T) (D : Trial p ε T w)
    (σ : ℝ) (ht : t ∈ Icc 0 T) :
    D.errV m x y σ t = heat p (ε*t) (σ⁻¹ • initialV p x y) +
      (advance p ε P.deposit t - heat p (ε*t) w) + advance p ε (driftGap P D m x y σ) t := by
  have he := H.param.1.le
  have hc : ContinuousOn (fun t => σ⁻¹ • dg p m x y ε t) (Icc 0 T) :=
    (slow_source_cont H).const_smul σ⁻¹
  have hd : ContinuousOn (fun t => σ⁻¹ • dg p m x y ε t - D.g t) (Icc 0 T) :=
    hc.sub D.contG
  have hm := mild_advance he ht (Regularize.actual_mild H).2
  rw [Trial.errV,hm,D.slow _ ht,smul_add]
  unfold driftGap
  rw [advance_sub p he ht hd ha.deposit.continuousOn,
    advance_sub p he ht hc D.contG,advance_smul p he ht.1]
  simp only [← heatCLM_eq_heat p _ (mul_nonneg he ht.1),map_smul]
  abel

end FoldExit.Coupling
