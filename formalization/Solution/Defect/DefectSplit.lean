module

public import Solution.Carrier.VaryingProfile

@[expose] public section

/-! # Splitting the scaled equation into its six error terms -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Defect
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

def shiftOp (hl : 0 < p.L) (H : Coupling.Columns) (γ : ℝ) :=
  mulXCLM p hl (H.fu - flat (-γ))

lemma shift_apply (hl : 0 < p.L) (H : Coupling.Columns) (γ : ℝ) (u : X) :
    shiftOp hl H γ u = H.first hl u + γ • u := by
  rw [shiftOp,mulXCLM_apply,← subtract_flat hl,neg_smul,sub_neg_eq_add]

lemma split (hl : 0 < p.L) (hγ : 0 < γ) (H : Coupling.Columns) (M : ℝ)
    (ξ η z w f g : X) :
    dampInv p hγ (M • f + γ • M • ξ - g) - w =
      dampInv p hγ (shiftOp hl H γ (M • ξ - w)) +
      dampInv p hγ (shiftOp hl H γ w) +
      dampInv p hγ (M • H.second hl (η-z)) +
      dampInv p hγ (M • (H.second hl z - w)) +
      dampInv p hγ (M • (f-H.top hl ξ η)) -
      dampInv p hγ g + (M • dampInv p hγ w - w) := by
  simp only [shift_apply,Coupling.Columns.top,map_add,map_sub,map_smul]
  module

lemma small_feedback (hl : 0 < p.L) (hγ : 0 < γ)
    (hc : Coupling.Controlled p 3 γ L H₀) (u : X) :
    l2 p (dampInv p hγ (shiftOp hl H₀ γ u)) ≤ 1/2*l2 p u := by
  refine (dampInv_energy p hγ _).trans ?_
  rw [shiftOp,mulXCLM_apply,Dual.mul_eq hl]
  refine (mul_le_mul_of_nonneg_left (hc.fu.1.apply hl (by decide : 1 ≤ 0+2) u)
    (inv_pos.mpr hγ).le).trans_eq ?_
  rw [l2]
  field_simp

lemma weak_feedback (hl : 0 < p.L) (hγ : 0 < γ)
    (hc : Coupling.Controlled p 3 γ L H₀) (u : X) :
    l2 p (dampInv p hγ (shiftOp hl H₀ γ u)) ≤ (1+γ⁻¹)*(L * ‖lower p 3 u‖) :=
  (dampInv_weak p hγ _).trans (mul_le_mul_of_nonneg_left
    (product_estimate hl hc.fu.2 u) (by positivity))

lemma lower_seven (p : Model) (a b c d e f g : X) :
    l2 p (a+b+c+d+e-f+g) ≤ l2 p a + l2 p b + l2 p c + l2 p d + l2 p e + l2 p f + l2 p g := by
  simp only [l2,map_add,map_sub]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)

lemma scaled_force (hγ : 0 < γ) (hm : 0 ≤ M) (u : X) :
    l2 p (dampInv p hγ (M • u)) ≤ (1+γ⁻¹)*(M*‖lower p 3 u‖) := by
  refine (dampInv_weak p hγ _).trans_eq ?_
  rw [map_smul,norm_smul,Real.norm_of_nonneg hm]

end FoldExit.Defect
