module

public import Solution.Expansion.SingleRemainder

@[expose] public section

/-! # An integrated energy inequality for one damped mode -/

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

lemma scalar_balance (hγ : 0 < γ) (hC : 0 < C) (h₁ : γ ≤ C) (ht : 0 ≤ T)
    (hu : ContinuousOn R (Icc 0 T)) (hf : ContinuousOn S (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt R (C * (S t - R t)) t) :
    (∫ t in (0:ℝ)..T, R t ^ 2) ≤ γ⁻¹ * R 0 ^ 2 + ∫ t in (0:ℝ)..T, S t ^ 2 := by
  let f := fun t => C⁻¹ * R t ^ 2
  let g := fun t => 2 * R t * (S t - R t)
  have hg : ContinuousOn g (Icc 0 T) :=
    (continuousOn_const.mul hu).mul (hf.sub hu)
  have dg : ∀ t ∈ Ioo 0 T, HasDerivAt f (g t) t := by
    intro t ht'
    refine (((hd t ht').pow 2).const_mul C⁻¹).congr_deriv ?_
    norm_num [g]
    field_simp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (continuousOn_const.mul (hu.pow 2)) dg (hg.intervalIntegrable_of_Icc ht)
  have hR := (hu.pow 2).intervalIntegrable_of_Icc (μ:=volume) ht
  have hS := (hf.pow 2).intervalIntegrable_of_Icc (μ:=volume) ht
  have hh := intervalIntegral.integral_mono_on ht (hg.intervalIntegrable_of_Icc ht)
    (hS.sub hR) (fun t _ => show g t ≤ S t ^ 2 - R t ^ 2 by
      unfold g; nlinarith only [sq_nonneg (S t - R t)])
  rw [he,intervalIntegral.integral_sub hS hR] at hh
  have h0 := mul_le_mul_of_nonneg_right (inv_anti₀ hγ h₁) (sq_nonneg (R 0))
  have hT : 0 ≤ C⁻¹ * R T ^ 2 := by positivity
  simp only [Pi.mul_apply, Pi.pow_apply] at hh
  linarith only [hh,h0,hT]

def partialEnergy (U : ℝ → X) (n : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range n, U t j ^ 2

lemma partial_bound (U : ℝ → X) (n : ℕ) (t : ℝ) : partialEnergy U n t ≤ ‖U t‖ ^ 2 := by
  rw [norm_sq_eq_tsum]
  exact (summable_sq (U t)).sum_le_tsum _ (fun _ _ => sq_nonneg _)

lemma mode_cont (hU : ContinuousOn U (Icc 0 T)) (j : ℕ) :
    ContinuousOn (fun t => U t j) (Icc 0 T) :=
  (coordCLM j).continuous.comp_continuousOn hU

lemma partial_cont (hU : ContinuousOn U (Icc 0 T)) (n : ℕ) :
    ContinuousOn (partialEnergy U n) (Icc 0 T) :=
  continuousOn_finsetSum _ fun j _ => (mode_cont hU j).pow 2

lemma partial_limit (ht : 0 ≤ T) (hU : ContinuousOn U (Icc 0 T)) :
    Tendsto (fun n => ∫ t in (0:ℝ)..T, partialEnergy U n t) atTop
      (𝓝 (∫ t in (0:ℝ)..T, ‖U t‖ ^ 2)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖U t‖ ^ 2) ?_ ?_ ((hU.norm.pow 2).intervalIntegrable_of_Icc ht) ?_
  · refine Eventually.of_forall fun n => ?_
    rw [uIoc_of_le ht]
    exact ((partial_cont hU n).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact Eventually.of_forall fun n => ae_of_all _ fun t _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ partialEnergy U n t from
        Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact partial_bound U n t
  refine ae_of_all _ fun t _ => ?_
  rw [norm_sq_eq_tsum]
  exact (summable_sq (U t)).hasSum.tendsto_sum_nat

end FoldExit.Damped
