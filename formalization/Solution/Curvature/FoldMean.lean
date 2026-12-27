module

public import Solution.Curvature.FoldFirstOrder

public section

/-! # Vanishing fast mean shift from the derivative of the null condition -/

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

lemma tangentU_test (ha : admissible p) (W : Domain ip B m) (w : X) :
    avg (bend p (tangentU ip w) (tangentV ip w) (flat 1) 0) = 0 := by
  have hn := zero_ray (null_regular W) w
  have he := forceD_curve ha (U:=fun t : ℝ => fastProfile ip (t • w))
    (V:=fun t : ℝ => slowProfile ip (t • w)) (Y:=fun t : ℝ => nullProfile ip (t • w))
    (Z₁:=fun _ => 0) (by rw [zero_smul,fast_zero W]) (by rw [zero_smul,slow_zero W])
    (fast_ray W w) (slow_ray ip w) hn (hasDerivAt_const 0 _)
  rw [zero_smul,null_zero W,sub_zero] at he
  have hh := avgCLM.hasFDerivAt.comp_hasDerivAt 0 he
  exact hh.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (((ray_limit w).eventually (near_projection ip)).mono fun _ hx => null_balance W hx))

lemma tangentU_mean (ha : admissible p) (W : Domain ip B m) (w : X) :
    avg (tangentU ip w) = 0 := by
  have h := tangentU_test ha W w
  rw [bend,mulX_comm p _ (flat 1),mulX_flat p ha.1,one_smul,← mulXCLM_apply p ha.1 _ 0,
    map_zero,add_zero,reactionSlope,pure_fast ha] at h
  change avgCLM ((2:ℝ) • tangentU ip w+dy (dx p.f) 0 • tangentV ip w) = 0 at h
  have he : avgCLM (tangentV ip w) = 0 := tangentV_mean ha W w
  rw [map_add,map_smul,map_smul,he,smul_zero,add_zero,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

lemma tangentU_coord (ha : admissible p) (W : Domain ip B m) (w : X) (hj : 0 < j) :
    tangentU ip w j = -(μ p j)⁻¹*w j := by
  have hx := mu_pos ha.1 hj
  have h := tangent_lap ha W w j
  rw [tangentV_eq ha W,Q_apply,ite_eq_right hj.ne'] at h
  rw [h]
  field_simp

lemma tangentU_axis (ha : admissible p) (W : Domain ip B m) (hj : 0 < j) :
    tangentU ip (axis j) = -(μ p j)⁻¹ • axis j := by
  ext k
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k
    rw [axis_apply j 0,ite_eq_right hj.ne,mul_zero]
    exact tangentU_mean ha W _
  rw [tangentU_coord ha W _ hk,axis_apply]
  split
  · subst k; rfl
  simp

end FoldExit.Curvature
