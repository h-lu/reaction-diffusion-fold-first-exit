module

public import Solution.Phase.NormalCancellation

@[expose] public section

/-! # Normalized Taylor errors in the scalar equation and the normal component -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Phase
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}

def scalar (r q : Run) (δ σ t : ℝ) := σ⁻¹*ax r q δ t

def slopeError (ip : IncomingParams p) (r q : Run) (δ σ t : ℝ) :=
  derivWithin (scalar r q δ σ) (Iic t) t - slopeAt ip r t * scalar r q δ σ t

def linearError (ip : IncomingParams p) (r q : Run) (δ σ t : ℝ) :=
  slopeError ip r q δ σ t - normalAt ip r t (σ⁻¹ • vx r q δ t)

def amplitudeX (d : FactorsX B₀) (K A : ℝ) := B₀.widthX*(d.core K*A)

def transient (p : Model) (τ ε t : ℝ) := Span.decay p (τ/ε) t

def scalarCost (d : FactorsX B₀) (A K τ ε σ t : ℝ) :=
  B₀.C * (amplitudeX d K A)^2 * (σ/η ε^2) +
  (μ p 1/8*(transient p τ ε t*((1+B₀.K)*A)) +
    B₀.remainder*(amplitudeX d K A*η ε^2))

def normalCost (d : FactorsX B₀) (A K τ ε t : ℝ) :=
  transient p τ ε t*((1+B₀.K)*A) + B₀.gain*(amplitudeX d K A*η ε^2)

lemma scaled_mean (P : Climb d r q z₀ M K ε (A*σ) δ (τ/ε) T) (hs : 0 < σ)
    (ht : t ∈ Icc (τ/ε) T) :
    HasDerivWithinAt (scalar r q δ σ) (derivWithin (scalar r q δ σ) (Iic t) t) (Iic t) t ∧
    |linearError ip r q δ σ t| ≤ scalarCost d A K τ ε σ t := by
  obtain ⟨D,hD,hb⟩ := P.slab.mean P.outer.small.1 P.global ht
  have hd : HasDerivWithinAt (scalar r q δ σ) (σ⁻¹*D) (Iic t) t := hD.const_mul _
  rw [hd.derivWithin (uniqueDiffWithinAt_Iic _)]
  refine ⟨hd,?_⟩
  have hp := P.slab.eps
  have hx := eta_positive hp
  have h₀ := P.slab.initial P.outer.small.1 P.init
  have h₁ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ Span.decay p (τ/ε) t from (Real.exp_pos _).le)
  have h₂ := hb.trans (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (div_nonneg (mu_nonneg p 1) (by norm_num : (0:ℝ) ≤ 8))) le_rfl))
  rw [linearError,slopeError,hd.derivWithin (uniqueDiffWithinAt_Iic _),
    scalar,map_smul,smul_eq_mul,mul_left_comm (slopeAt ip r t),← mul_sub,← mul_sub,
    abs_mul,abs_of_pos (inv_pos.mpr hs),← div_eq_inv_mul,div_le_iff₀ hs]
  refine h₂.trans_eq ?_
  unfold scalarCost amplitudeX transient Span.decay
  have he : ε * (B₀.widthX*(d.core K*(A*σ)/η ε)) = B₀.widthX*(d.core K*A)*η ε^2*σ := by
    conv_lhs => lhs; rw [← eta_cube hp]
    field_simp
  rw [he]
  field_simp

lemma scaled_normal (P : Climb d r q z₀ M K ε (A*σ) δ (τ/ε) T) (hs : 0 < σ)
    (ht : t ∈ Icc (τ/ε) T) :
    ‖σ⁻¹ • residualX ip r q δ t‖ ≤ normalCost d A K τ ε t := by
  have hp := P.slab.eps
  have hx := eta_positive hp
  have h₀ := P.slab.initial P.outer.small.1 P.init
  have h₁ := P.slab.decay P.outer.small.1 P.global ht
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),← div_eq_inv_mul,div_le_iff₀ hs]
  refine (h₁.trans (add_le_add (mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le)
    le_rfl)).trans_eq ?_
  unfold normalCost transient amplitudeX Span.decay
  have he : ε * (B₀.widthX*(d.core K*(A*σ)/η ε)) = B₀.widthX*(d.core K*A)*η ε^2*σ := by
    conv_lhs => lhs; rw [← eta_cube hp]
    field_simp
  rw [he]
  ring

end FoldExit.Phase
