module

public import Solution.Kick.DriftIdentity

@[expose] public section

/-! # Majorants of the errors in the two linearized equations -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kick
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
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}

def Trial.forcingError (D : Trial p ε T w) (m : Family) (x y : Input) (σ t : ℝ) :=
  σ⁻¹ * pointError p m x y ε t + D.defect (m.run 0 ε x) t

lemma Trial.majorant (D : Trial p ε T w) (P : Motion h x y ε T) (hs : 0 < σ) :
    Majorant T (D.forcingError m x y σ) :=
  ((point_majorant P).left (inv_pos.mpr hs).le).plus (D.regular P)

lemma scaled_error (p : Model) (hk : 2 ≤ k) (hs : 0 < σ)
    (hu : ‖lower p 2 u‖ ≤ A) (hv : ‖v‖ ≤ C) :
    ‖lower p k (σ⁻¹ • u + v)‖ ≤ σ⁻¹ * A + C := by
  rw [map_add,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  apply add_le_add (mul_le_mul_of_nonneg_left ((Correction.lower_antitone p hk u).trans hu)
    (inv_pos.mpr hs).le)
  exact (Correction.lower_antitone p (Nat.zero_le k) v).trans (by rw [lower_zero]; exact hv)

lemma Trial.boundG (D : Trial p ε T w) (hp : quadraticModel p) (P : Motion h x y ε T)
    (hm : uniformMatrix h x k L) (hk : 2 ≤ k) (hs : 0 < σ) (ht : t ∈ Icc 0 T) :
    ‖lower p k (D.errG m x y σ t)‖ ≤
      L * (‖lower p k (D.errU m x y σ t)‖ + ‖lower p k (D.errV m x y σ t)‖) +
        D.forcingError m x y σ t := by
  rw [D.equationG hp P ht,map_add]
  apply (norm_add_le _ _).trans
  exact add_le_add ((hm.2 P _ ht).slow_bound ip.rp.fc.fb.hL _ _)
    (scaled_error p hk hs (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))

lemma Trial.boundF (D : Trial p ε T w) (hp : quadraticModel p) (P : Motion h x y ε T)
    (hm : uniformMatrix h x k L) (hk : 2 ≤ k) (hs : 0 < σ) (ht : t ∈ Icc 0 T) :
    let γ := dissipation p B.b
    let r := m.run 0 ε x
    let ξ := D.errU m x y σ t
    ‖lower p k (D.errF m x y σ t - (-γ) • ξ - mulX p ((2:ℝ) • r.u t - flat (-γ)) ξ)‖ ≤
      L * ‖lower p k (D.errV m x y σ t)‖ + D.forcingError m x y σ t := by
  dsimp only
  rw [D.equationF hp P ht,add_sub_right_comm,add_sub_right_comm,
    shift_identity ip.rp.fc.fb.hL,map_add]
  apply (norm_add_le _ _).trans
  rw [map_neg,norm_neg]
  exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) hm.1)
    (scaled_error p hk hs (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _)))

end FoldExit.Kick
