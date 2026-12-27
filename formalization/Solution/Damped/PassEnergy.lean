module

public import Solution.Damped.ModeBalance

public section

/-! # Time energy summed over the full spectrum -/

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

lemma partial_integral (ht : 0 ≤ T) (hU : ContinuousOn U (Icc 0 T)) (n : ℕ) :
    (∫ t in (0:ℝ)..T, partialEnergy U n t) =
      ∑ j ∈ Finset.range n, ∫ t in (0:ℝ)..T, U t j ^ 2 :=
  intervalIntegral.integral_finsetSum (f := fun j t => U t j ^ 2)
    (fun j _ => ((mode_cont hU j).pow 2).intervalIntegrable_of_Icc ht)

lemma full_balance (p : Model) (hγ : 0 < γ) (ht : 0 ≤ T)
    (hu : ContinuousOn U (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∀ j, HasDerivAt (fun s => U s j)
      ((γ + μ p j) * (f t j - U t j)) t) :
    (∫ t in (0:ℝ)..T, ‖U t‖ ^ 2) ≤ γ⁻¹ * ‖U 0‖ ^ 2 + ∫ t in (0:ℝ)..T, ‖f t‖ ^ 2 := by
  apply le_of_tendsto_of_tendsto (partial_limit ht hu)
    ((partial_limit ht hf).const_add (γ⁻¹ * ‖U 0‖ ^ 2))
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [partial_integral ht hu,partial_integral ht hf]
  have hh := Finset.sum_le_sum (s:=Finset.range n) fun j _ =>
    scalar_balance hγ (add_pos_of_pos_of_nonneg hγ (mu_nonneg p j))
      (le_add_of_nonneg_right (mu_nonneg p j)) ht (mode_cont hu j) (mode_cont hf j)
        (fun t ht' => hd t ht' j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (partial_bound U n 0)
    (inv_pos.mpr hγ).le) le_rfl)

lemma mass_balance (p : Model) (hγ : 0 < γ) (ht : 0 ≤ T) (he : 0 ≤ ε)
    (hu : ContinuousOn U (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∀ j, HasDerivAt (fun s => U s j)
      ((γ + μ p j) * (f t j - U t j)) t) :
    mass ε T (fun t => l2 p (U t) ^ 2) ≤
      ε * (γ⁻¹ * l2 p (U 0) ^ 2) + mass ε T (fun t => l2 p (f t) ^ 2) := by
  have hh : ∀ t ∈ Ioo 0 T, ∀ j, HasDerivAt (fun s => lower p 1 (U s) j)
      ((γ + μ p j) * (lower p 1 (f t) j - lower p 1 (U t) j)) t := by
    intro t ht' j
    simp only [lower_apply]
    refine ((hd t ht' j).div_const _).congr_deriv ?_
    ring
  have h := full_balance p hγ ht ((lower p 1).continuous.comp_continuousOn hu)
    ((lower p 1).continuous.comp_continuousOn hf) hh
  exact (mul_le_mul_of_nonneg_left h he).trans_eq (mul_add _ _ _)

end FoldExit.Damped
