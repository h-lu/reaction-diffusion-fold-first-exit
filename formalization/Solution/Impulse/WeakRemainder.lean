module

public import Solution.Impulse.ExampleRemainder

@[expose] public section

/-! # Quadratic errors in the two lowered drift components -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Impulse
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}

def sourceFactor (p : Model) (C : ℝ) := cost p 0 + 4 * cost p 0 ^ 2 * C

lemma sourceFactor_pos (p : Model) (hc : 0 ≤ C) : 0 < sourceFactor p C := by
  have := cost_pos p 0
  unfold sourceFactor
  positivity

lemma rest_bound (hl : 0 < p.L) (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C) (hv' : ‖v'‖ ≤ C)
    (hx : ‖lower p 1 ξ‖ ≤ A) (hy : ‖lower p 1 (η-w)‖ ≤ A)
    (hx' : ‖lower p 1 ξ‖ ≤ D) (hy' : ‖lower p 1 η‖ ≤ D) (hw : ‖lower p 1 w‖ ≤ D) :
    ‖lower p 2 (mulX p ξ ξ)‖ + ‖lower p 2 (slowRest p u v v' ξ η w)‖ ≤ sourceFactor p C * A * D := by
  have hp := cost_pos p 0
  have ha := (norm_nonneg _).trans hx
  have ht : ‖lower p 1 (η+w)‖ ≤ D+D := by
    rw [map_add]; exact (norm_add_le _ _).trans (add_le_add hy' hw)
  have hf := (product_two hl ξ ξ).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hx hp.le) hx' (norm_nonneg _) (by positivity))
  have hg := triple_two hl hu hy ht
  have hg' := triple_two hl ((norm_add_le _ _).trans (add_le_add hv hv')) hx hy'
  unfold slowRest
  apply le_trans (add_le_add hf (projected_two _ _))
  rw [map_add]
  refine (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add hg hg'))).trans_eq ?_
  unfold sourceFactor
  ring

end FoldExit.Impulse
