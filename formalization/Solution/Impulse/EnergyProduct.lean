module

public import Solution.Injection.PacketMass

public section

/-! # L² by L² multiplication into X⁻¹ -/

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

lemma product_two (hl : 0 < p.L) (u v : X) :
    ‖lower p 2 (mulX p u v)‖ ≤ cost p 0 * ‖lower p 1 u‖ * ‖lower p 1 v‖ := by
  have h₁ := cost_pos p 0
  change weak p 0 (mulX p u v) ≤ _
  apply weak_test (by positivity)
  intro w A hw
  rw [Dual.mul_eq hl,move_product hl,← coefficients_inner]
  have h₂ := Dual.product_bound hl hw (by decide : 1 ≤ 0+2) u
  rw [← Dual.mul_eq hl,mulX_comm, Dual.mul_eq hl] at h₂
  rw [← lower_one,← lower_one]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans_eq (by ring))

lemma projected_two (p : Model) (u : X) : ‖lower p 2 (Q u)‖ ≤ ‖lower p 2 u‖ := by
  rw [lower_Q]; exact norm_Q_le _

lemma triple_two (hl : 0 < p.L) (hu : ‖u‖ ≤ C) (hv : ‖lower p 1 v‖ ≤ A)
    (hw : ‖lower p 1 w‖ ≤ D) :
    ‖lower p 2 (mulX p u (mulX p v w))‖ ≤ cost p 0*C*(cost p 0*A*D) := by
  have hp := cost_pos p 0
  have hc := (norm_nonneg _).trans hu
  have ha := (norm_nonneg _).trans hv
  refine (weak_multiply hl _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hu hp.le)
    ((product_two hl _ _).trans ?_) (norm_nonneg _) (by positivity))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hv hp.le) hw (norm_nonneg _) (by positivity)

end FoldExit.Impulse
