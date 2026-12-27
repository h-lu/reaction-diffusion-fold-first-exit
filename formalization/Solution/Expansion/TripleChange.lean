module

public import Solution.Expansion.PointwiseFields

@[expose] public section

/-! # Perturbing a coefficient and two factors in the weak norm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Expansion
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

lemma decompose (hl : 0 < p.L) (w w' u v u' v' : X) :
    triple p w' u v - triple p w u' v' =
      triple p (w'-w) u v + triple p w (u-u') v + triple p w u' (v-v') := by
  apply values_ext hl
  intro s _
  simp only [triple,value_add hl,value_subtract hl,Relaxation.value_product hl]
  ring

def price (p : Model) (K a A C : ℝ) :=
  cost p 0 * K * (a*C + 2*A) * C

lemma lower_three (p : Model) (u v w : X) :
    ‖lower p 2 (u + v + w)‖ ≤ ‖lower p 2 u‖ + ‖lower p 2 v‖ + ‖lower p 2 w‖ := by
  rw [map_add,map_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

lemma change_triple (hl : 0 < p.L) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hw : small p w K) (hw' : small p (w'-w) (K*a))
    (hu : l2 p u ≤ C) (hv : l2 p v ≤ C) (hu' : l2 p u' ≤ C)
    (h₁ : l2 p (u-u') ≤ A) (h₂ : l2 p (v-v') ≤ A) :
    ‖lower p 2 (triple p w' u v - triple p w u' v')‖ ≤ price p K a A C := by
  rw [decompose hl]
  refine (lower_three p _ _ _).trans ((add_le_add (add_le_add
    (hw'.triple hl (mul_nonneg hK ha) hu hv) (hw.triple hl hK h₁ hv))
    (hw.triple hl hK hu' h₂)).trans_eq ?_)
  unfold price
  ring

structure PairFit (p : Model) (a A C : ℝ) (u v u' v' : X) : Prop where
  sizeU : l2 p u ≤ C
  sizeV : l2 p v ≤ C
  refU : l2 p u' ≤ C
  refV : l2 p v' ≤ C
  errU : l2 p (u-u') ≤ A
  errV : l2 p (v-v') ≤ A
  smallU : small p u a
  smallV : small p v a
  nn : 0 ≤ a

lemma mixed_total (u v w u' v' w' : X) (p : Model)
    (hu : ‖lower p 2 (u-u')‖ ≤ A) (hv : ‖lower p 2 (v-v')‖ ≤ A)
    (hw : ‖lower p 2 (w-w')‖ ≤ A) :
    ‖lower p 2 (u + (2:ℝ) • v + w - (u' + (2:ℝ) • v' + w'))‖ ≤ 4*A := by
  rw [show u + (2:ℝ) • v + w - (u' + (2:ℝ) • v' + w') =
    u-u' + (2:ℝ) • (v-v') + (w-w') by rw [smul_sub]; abel]
  refine (lower_three p _ _ _).trans ?_
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [hu,hv,hw]

end FoldExit.Expansion
