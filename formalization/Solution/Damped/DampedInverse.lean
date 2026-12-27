module

public import Solution.Damped.PassEnergy

@[expose] public section

/-! # The diagonal inverse on the energy scale and two orders below it -/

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

lemma inverse_rate (hγ : 0 < γ) (p : Model) (j : ℕ) :
    |(γ + μ p j)⁻¹| ≤ γ⁻¹ := by
  rw [abs_of_pos (inv_pos.mpr (add_pos_of_pos_of_nonneg hγ (mu_nonneg p j)))]
  exact inv_anti₀ hγ (le_add_of_nonneg_right (mu_nonneg p j))

def dampInv (p : Model) (hγ : 0 < γ) : X →L[ℝ] X :=
  diagCLM (fun j => (γ + μ p j)⁻¹) γ⁻¹ (inv_pos.mpr hγ).le (inverse_rate hγ p)

lemma dampInv_apply (p : Model) (hγ : 0 < γ) (u : X) (j : ℕ) :
    dampInv p hγ u j = (γ + μ p j)⁻¹ * u j := by
  rw [dampInv,diagCLM_apply]

lemma dampInv_energy (p : Model) (hγ : 0 < γ) (u : X) :
    l2 p (dampInv p hγ u) ≤ γ⁻¹ * l2 p u := by
  have he : lower p 1 (dampInv p hγ u) = dampInv p hγ (lower p 1 u) := by
    ext j
    rw [lower_apply,dampInv_apply,dampInv_apply,lower_apply,mul_div_assoc]
  rw [l2,l2,he]
  exact (ContinuousLinearMap.le_of_opNorm_le _ (norm_diagCLM_le _ _ _ _) _)

lemma dampInv_weak (p : Model) (hγ : 0 < γ) (u : X) :
    l2 p (dampInv p hγ u) ≤ (1+γ⁻¹) * ‖lower p 3 u‖ := by
  have hc : 0 < 1+γ⁻¹ := by positivity
  rw [l2,← Real.norm_of_nonneg hc.le,← norm_smul,lower_add p 2 1]
  apply Analytic.compare_norm
  intro j
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lower_apply p 2,Real.sqrt_sq (q_pos p j).le,
    lower_apply,lower_apply,dampInv_apply,mul_div_assoc,abs_mul,abs_mul,abs_div _ (q p j),
    abs_of_pos (q_pos p j),abs_of_pos hc,← mul_div_assoc,div_eq_mul_inv _ (q p j),mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hm := mu_nonneg p j
  have hd := add_pos_of_pos_of_nonneg hγ hm
  rw [abs_of_pos (inv_pos.mpr hd),← div_eq_mul_inv,le_div_iff₀ (q_pos p j),
    inv_mul_le_iff₀ hd,q]
  have hinv := inv_pos.mpr hγ
  nlinarith only [mul_inv_cancel₀ hγ.ne',mul_nonneg hm hinv.le,hγ]

end FoldExit.Damped
