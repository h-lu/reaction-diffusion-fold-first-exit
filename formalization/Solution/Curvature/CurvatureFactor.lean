module

public import Solution.Curvature.BendIdentity

@[expose] public section

/-! # Exact curvature coefficient in each nonconstant cosine mode -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Curvature
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
open FoldExit.Sensitivity FoldExit.Correction
variable {W : Domain ip B m}
open FoldExit.Tails
open FoldExit.Homogeneous
variable {φ : Reaction} {h : State} {Y Z₁ Z₂ : ℝ → X}

def curvature (p : Model) (j : ℕ) :=
  (μ p j)⁻¹ ^ 2 - dy (dx p.f) 0*(μ p j)⁻¹ + dy (dy p.f) 0/2

lemma mean_axis (hl : 0 < p.L) (j : ℕ) (c : ℝ) (v : X) :
    avg (mulX p (c • axis j) v) = c*v j/q p j := by
  rw [Memory.avg_mul hl,tsum_eq_single j]
  · rw [coef,coef,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply,ite_eq_left rfl,
      mul_one,div_mul_div_comm,← sq,Real.sq_sqrt (q_pos _ _).le,mul_comm]
  intro k hk
  simp [coef,axis_apply,hk]

lemma axis_slope (ha : admissible p) (W : Domain ip B m) (hj : 0 < j) (φ : Reaction) :
    reactionSlope φ (tangentU ip (axis j)) (tangentV ip (axis j)) =
      (dx φ 0 * (-(μ p j)⁻¹) + dy φ 0) • axis j := by
  rw [reactionSlope,tangentU_axis ha W hj,tangentV_eq ha W,axis_Q hj,smul_smul,add_smul]

lemma axis_bend (ha : admissible p) (W : Domain ip B m) (hj : 0 < j) (y : X) :
    hessian ip (axis j) y = -(2*curvature p j)*y j/q p j := by
  rw [height_bend ha W,bend,axis_slope ha W hj,axis_slope ha W hj,
    show ∀ a b : X, avg (a+b) = avg a+avg b from fun _ _ => rfl,
    mean_axis ha.1,mean_axis ha.1,tangentU_coord ha W _ hj,tangentV_eq ha W,
    Q_apply,ite_eq_right hj.ne',pure_fast ha,mixed ha,curvature]
  ring

end FoldExit.Curvature
