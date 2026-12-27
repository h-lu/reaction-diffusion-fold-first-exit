module

public import Solution.FirstVariation.LiftedTrials

@[expose] public section

/-! # A constant bound for both trial defects in the rescaled time integral -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.FirstVariation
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
open FoldExit.Coupling FoldExit.Relaxation FoldExit.Recovery FoldExit.Regularize
variable {φ : Reaction} {ξ η : X}
variable {L₀ : Linearized W v} {Ref : Guide L₀ τ w}

lemma top_bound {H : Columns} (hc : Coupling.Controlled p k γ L H) (hl : 0 < p.L)
    (hL : 0 ≤ L) (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C) :
    ‖lower p k (H.top hl u v)‖ ≤ (L*C + |γ| * C) + L*C := by
  have hu' := (Correction.lower_norm_le p k u).trans hu
  have hv' := (Correction.lower_norm_le p k v).trans hv
  rw [Columns.top,map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_
    ((product_estimate hl hc.fv v).trans (mul_le_mul_of_nonneg_left hv' hL)))
  have he : H.first hl u = mulXCLM p hl (H.fu - flat (-γ)) u + (-γ) • u := by
    rw [mulXCLM_apply,← subtract_flat hl,sub_add_cancel]
  rw [he,map_add,map_smul]
  refine (norm_add_le _ _).trans (add_le_add
    ((product_estimate hl hc.fu.2 u).trans (mul_le_mul_of_nonneg_left hu' hL)) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_neg]
  exact mul_le_mul_of_nonneg_left hu' (abs_nonneg _)

def ceiling (γ L C : ℝ) := (L*C + |γ| * C + L*C + C) + (L*(C+C) + C)

lemma trial_bound (hl : 0 < p.L) (hc : Coupling.Controlled p k γ L (Coupling.actual p ε r t))
    (hL : 0 ≤ L) (hb : Relaxation.Bounded D C) (ht : t ∈ Icc 0 T) :
    trialCost hl k D r t ≤ ceiling γ L C := by
  obtain ⟨hu,hv,hf,hg⟩ := hb t ht
  rw [trialCost,missF,missG,map_sub,map_sub]
  exact add_le_add
    ((norm_sub_le _ _).trans (add_le_add (top_bound hc hl hL hu hv)
      ((Correction.lower_norm_le p k _).trans hf)))
    ((norm_sub_le _ _).trans (add_le_add ((hc.slow hl _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add
        ((Correction.lower_norm_le p k _).trans hu)
        ((Correction.lower_norm_le p k _).trans hv)) hL))
      ((Correction.lower_norm_le p k _).trans hg)))

end FoldExit.FirstVariation
