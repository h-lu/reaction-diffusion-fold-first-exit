module

public import Solution.Expansion.LocalizedProbes

@[expose] public section

/-! # The full Hessian acting on a pair of spatial increments -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Expansion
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
open FoldExit.Background
variable {ψ : Reaction} {Z : X →L[ℝ] X}
open FoldExit.Principal
variable {z₀ : ℝ × ℝ} {u' v' ξ η : X}

lemma cross {z : State} (hf : ContDiffAt ℝ ∞ φ z) : dy (dx φ) z = dx (dy φ) z := by
  have he (h k : State) : partialR (partialR φ h) k z = fderiv ℝ (fderiv ℝ φ) z k h := by
    let L : (State →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ h
    have hd := (hf.fderiv_right (by simp : (1:WithTop ℕ∞)+1 ≤ ∞)).differentiableAt (by simp)
    exact DFunLike.congr_fun (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv k
  rw [dx,dy,dx,dy,he,he]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

def triple (p : Model) (w u v : X) := mulX p w (mulX p u v)

def quadratic (p : Model) (φ : Reaction) (ε : ℝ) (u v ξ η : X) :=
  triple p (react p (hessian 0 φ) ε u v) η η +
    (2:ℝ) • triple p (react p (hessian 1 φ) ε u v) ξ η +
    triple p (react p (hessian 2 φ) ε u v) ξ ξ

lemma quadratic_eq (hl : 0 < p.L) (hf : regularOn φ δ) (hr : Range p δ C ε u v) (ξ η : X) :
    mulX p (FirstVariation.rate hl (dx φ) ε u v ξ η) ξ +
    mulX p (FirstVariation.rate hl (dy φ) ε u v ξ η) η = quadratic p φ ε u v ξ η := by
  apply values_ext hl
  intro a ha
  simp only [FirstVariation.rate,mulXCLM_apply,quadratic,triple,value_add hl,
    value_smul,Relaxation.value_product hl]
  have he : value p (react p (dy (dx φ)) ε u v) a =
      value p (react p (dx (dy φ)) ε u v) a := by
    rw [react_value hl ((hf.partial (1,0,0)).partial (0,1,0)) hr ha,
      react_value hl ((hf.partial (0,1,0)).partial (1,0,0)) hr ha]
    exact cross (hf _ (hr.inside hl a))
  rw [he]
  norm_num [hessian]
  ring

lemma rate_derivative (hl : 0 < p.L) (hf : regularOn φ δ) (hr : Range p δ C ε (U t) (V t))
    (hu : HasDerivAt U ξ t) (hv : HasDerivAt V η t) :
    HasDerivAt (fun s => FirstVariation.rate hl φ ε (U s) (V s) ξ η)
      (quadratic p φ ε (U t) (V t) ξ η) t := by
  have h₁ := rate_curve hl (hf.partial (1,0,0)) hr hu hv
  have h₂ := rate_curve hl (hf.partial (0,1,0)) hr hu hv
  have he := (((mulXCLM p hl).flip ξ).hasFDerivAt.comp_hasDerivAt t h₁).add
    (((mulXCLM p hl).flip η).hasFDerivAt.comp_hasDerivAt t h₂)
  rw [← quadratic_eq hl hf hr,← mulXCLM_apply p hl,← mulXCLM_apply p hl]
  exact he

end FoldExit.Expansion
