module

public import Solution.Defect.RefinedFit

@[expose] public section

/-! # The normalized second-order source at each positive index -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.PositiveIndex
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
variable {w' : X} {c₀ : ℝ}
open FoldExit.Expansion
variable {D₀ : ℝ}
variable {A₀ : Damped.Constants h x}
open FoldExit.Damped FoldExit.Homogeneous
open FoldExit.Packets hiding packet
variable {hγ : 0 < γ} {z₁ : ℕ → X}
open FoldExit.Carrier
variable {H₀ : Coupling.Columns} {ξ₀ η₀ ρ₀ : X} {a₀ c₁ D₁ D₂ : ℝ}
variable {Y₁ Y₂ : ℕ → ℝ → ℝ} {ω₀ : ℕ → ℝ}
open FoldExit.Defect
variable {r' : Run}

def principalPart (p : Model) (φ : Reaction) (d : ℕ) (ε : ℝ) (u v ξ η : X) :=
  if d = 1 then (2:ℝ) • triple p (react p (hessian 1 φ) ε u v) ξ η
  else triple p (react p (hessian 2 φ) ε u v) ξ ξ

lemma principal_eq (hl : 0 < p.L) (hR : Smoothing.Region ip δ) (hf : regularOn φ δ)
    (hr : Range p δ C ε u v) (hd : d = 1 ∨ d = 2) (z : X) :
    mulX p (react p (Principal.weight p false d φ) ε u v) (mulX p z z) =
      principalPart p φ d ε u v (mulXCLM p hl (react p (dy p.f) ε u v) z) z := by
  apply values_ext hl
  intro x hx
  have he := react_value hl (weight_regular hR hf false d) hr hx
  rcases hd with (rfl | rfl) <;>
    simp only [Relaxation.value_product hl,he,principalPart,ite_true,ite_false,
      OfNat.ofNat_ne_one,value_smul,triple,mulXCLM_apply,
      react_value hl (hessian_regular hf _) hr hx,
      react_value hl (hR.fast.partial (0,1,0)) hr hx] <;>
    norm_num [Principal.weight] <;> ring

lemma core_eq (hl : 0 < p.L) (hR : Smoothing.Region ip δ) (hf : regularOn φ δ)
    (hr : Range p δ C ε (r.u t) (r.v t)) (hd : d = 1 ∨ d = 2)
    (hm : 0 < μ p n) (j : ℕ) (α : ℝ) :
    let z := packet p false n j α ε t
    μ p n^d • (2:ℝ) • core p (Principal.weight p false d φ) ε r false d n j α t =
      principalPart p φ d ε (r.u t) (r.v t) ((Coupling.actual p ε r t).second hl z) z := by
  intro z
  simp only [core,smul_smul,discount,Bool.false_eq_true,ite_false,
    show μ p n^d * (2*((μ p n^d)⁻¹/2)) = 1 by field_simp,one_smul]
  exact principal_eq hl hR hf hr hd z

lemma scaled_one (hl : 0 < p.L) (hm : 0 < M) (φ : Reaction) (ε : ℝ) (u v ξ η : X) :
    M^1 • quadratic p φ ε u v ξ η =
      M^1 • triple p (react p (hessian 0 φ) ε u v) η η +
      (2:ℝ) • triple p (react p (hessian 1 φ) ε u v) (M • ξ) η +
      M⁻¹ • triple p (react p (hessian 2 φ) ε u v) (M • ξ) (M • ξ) := by
  apply values_ext hl
  intro x _
  simp only [quadratic,triple,value_add hl,value_smul,Relaxation.value_product hl,pow_one]
  field_simp

lemma scaled_two (hl : 0 < p.L) (M : ℝ) (φ : Reaction) (ε : ℝ) (u v ξ η : X) :
    M^2 • quadratic p φ ε u v ξ η =
      M^2 • triple p (react p (hessian 0 φ) ε u v) η η +
      (2:ℝ) • (M • triple p (react p (hessian 1 φ) ε u v) (M • ξ) η) +
      triple p (react p (hessian 2 φ) ε u v) (M • ξ) (M • ξ) := by
  apply values_ext hl
  intro x _
  simp only [quadratic,triple,value_add hl,value_smul,Relaxation.value_product hl]
  ring

end FoldExit.PositiveIndex
