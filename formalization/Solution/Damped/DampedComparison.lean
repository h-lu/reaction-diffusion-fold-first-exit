module

public import Solution.Damped.DampedInverse

@[expose] public section

/-! # Comparison with a differentiable reference path -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Damped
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

def deviation (p : Model) (hγ : 0 < γ) (U f V g : ℝ → X) (t : ℝ) :=
  dampInv p hγ (f t + γ • U t - g t) - V t

lemma sq_major (hR : Majorant T R) : Majorant T (fun t => R t ^ 2) :=
  ⟨hR.1.pow 2,fun _ _ => sq_nonneg _⟩

lemma young_deviation {x z : ℝ} (hz : 0 ≤ z) (h : z ≤ 3/4*x + b) :
    z^2 ≤ 3/4 * x^2 + 4*b^2 := by
  have h' := pow_le_pow_left₀ hz h 2
  nlinarith only [h',sq_nonneg (x-4*b)]

lemma compare_mass (hγ : 0 < γ) (ht : 0 ≤ T) (he : 0 ≤ ε)
    (hu : mild p 0 1 0 (Icc 0 T) u₀ f U) (hf : ContinuousOn f (Icc 0 T))
    (hv : ContinuousOn V (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt V (g t) t) (hR : Majorant T R)
    (hb : ∀ t ∈ Icc 0 T, l2 p (deviation p hγ U f V g t) ≤ 3/4*l2 p (U t - V t) + R t) :
    mass ε T (fun t => l2 p (U t - V t) ^ 2) ≤
      4 * (ε * (γ⁻¹ * l2 p (U 0 - V 0) ^ 2)) + 16 * mass ε T (fun t => R t ^ 2) := by
  have hw : ContinuousOn (deviation p hγ U f V g) (Icc 0 T) :=
    ((dampInv p hγ).continuous.comp_continuousOn
      ((hf.add ((continuousOn_const (c:=γ)).smul hu.2.1)).sub hg)).sub hv
  have der : ∀ t ∈ Ioo 0 T, ∀ j, HasDerivAt (fun s => (U s - V s) j)
      ((γ + μ p j) * (deviation p hγ U f V g t j - (U t - V t) j)) t := by
    intro t ht' j
    have h₁ := hasDerivAt_coord_mild hu hf ht' j
    have h₂ : HasDerivAt (fun s => V s j) (g t j) t :=
      (coordCLM j).hasFDerivAt.comp_hasDerivAt t (hd t ht')
    simp only [Pi.sub_apply,deviation,lp.coeFn_sub,lp.coeFn_add,lp.coeFn_smul,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,dampInv_apply]
    refine (h₁.sub h₂).congr_deriv ?_
    have hp := add_pos_of_pos_of_nonneg hγ (mu_nonneg p j)
    field_simp
    ring
  have hh := mass_balance p hγ ht he (hu.2.1.sub hv) hw der
  have hr := sq_major (majorant_norm (hu.2.1.sub hv) p 1)
  have hR' := sq_major hR
  have hz := mass_mono he ht (sq_major (majorant_norm hw p 1))
    ((hr.left (by norm_num : (0:ℝ) ≤ 3/4)).plus (hR'.left (by norm_num : (0:ℝ) ≤ 4)))
    (fun t ht' => young_deviation (norm_nonneg _) (hb t ht'))
  rw [mass_add ε ht (hr.left (by norm_num)) (hR'.left (by norm_num)),mass_left,mass_left] at hz
  simp only [l2,Convolution.component,Pi.sub_apply] at hh hz ⊢
  linarith only [hh,hz]

end FoldExit.Damped
