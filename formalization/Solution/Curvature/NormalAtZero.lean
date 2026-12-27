module

public import Solution.Curvature.FoldMean

public section

/-! # The normal at the origin and the reduced exit derivative at flat entrance -/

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

lemma height_profile (ip : IncomingParams p) :
    (graph ip).height = avgCLM - avgCLM ∘ slowProfile ip := by
  funext v
  rw [height_formula,Pi.sub_apply,Function.comp_apply]
  change avgCLM v-slowMean ip v = avgCLM v-avg (slowProfile ip v)
  rw [slow_average]

lemma normal_formula (ip : IncomingParams p)
    (hv : DifferentiableAt ℝ (slowProfile ip) v) (y : X) :
    fderiv ℝ (graph ip).height v y = avg y-avg (fderiv ℝ (slowProfile ip) v y) := by
  have he := (avgCLM.hasFDerivAt (x:=v)).sub (avgCLM.hasFDerivAt.comp v hv.hasFDerivAt)
  rw [height_profile,he.fderiv]
  rfl

lemma normal_zero (ha : admissible p) (W : Domain ip B m) (y : X) :
    fderiv ℝ (graph ip).height 0 y = avg y := by
  rw [normal_formula ip ((slow_regular ip).differentiableAt (by norm_num)),tangentV_mean ha W,
    sub_zero]

lemma terminal_avg_zero (P : Linearized W (flat B.b)) (y : X) :
    avg (P.final (QCLM y)) = 0 := by
  rw [QCLM_eq_Q,avg,central_final,Q_apply,ite_eq_left rfl,mul_zero]

lemma time_zero (ha : admissible p) (P : Linearized W (flat B.b)) (y : X) :
    timeD P y = 0 := by
  change -(normal ip (central B m) (central B m).V)⁻¹ *
    (fderiv ℝ (graph ip).height (central B m).v (P.final (QCLM y))) = 0
  rw [central_field W,normal_zero ha W,terminal_avg_zero,mul_zero]

lemma field_zero (ha : admissible p) (P : Linearized W (flat B.b)) (y : X) :
    fieldD P y = P.final (Q y) := by
  rw [fieldD,add_apply,ContinuousLinearMap.smulRight_apply,time_zero ha,zero_smul,add_zero,
    ContinuousLinearMap.comp_apply,QCLM_eq_Q]

lemma field_axis (ha : admissible p) (P : Linearized W (flat B.b)) (hj : 0 < j) :
    fieldD P (axis j) = gain ip B m j • axis j := by
  rw [field_zero ha,axis_Q hj,final_axis]

end FoldExit.Curvature
