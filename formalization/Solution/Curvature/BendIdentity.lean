module

public import Solution.Curvature.NormalAtZero

@[expose] public section

/-! # Second variation of the mean height from the stationary equations -/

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

def hessian (ip : IncomingParams p) := fderiv ℝ (fderiv ℝ (graph ip).height) 0

lemma normal_regular (W : Domain ip B m) :
    DifferentiableAt ℝ (fderiv ℝ (graph ip).height) 0 := by
  have hh := (flat_member W).height_regular
  change ContDiffAt ℝ 4 (graph ip).height (central B m).v at hh
  rw [central_field W] at hh
  exact (hh.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 4)).differentiableAt (by norm_num)

lemma tangent_ray {F : X → X} (hF : ContDiffAt ℝ 2 F 0) (w y : X) :
    HasDerivAt (fun t : ℝ => fderiv ℝ F (t • w) y) (fderiv ℝ (fderiv ℝ F) 0 w y) 0 := by
  have hd := (hF.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt
    (by norm_num)
  let L : (X →L[ℝ] X) →L[ℝ] X := ContinuousLinearMap.apply ℝ X y
  exact L.hasFDerivAt.comp_hasDerivAt _ (zero_ray hd w)

lemma mean_bend (ha : admissible p) (W : Domain ip B m) (w y : X) :
    avg (fderiv ℝ (fderiv ℝ (slowProfile ip)) 0 w y) =
    avg (bend p (tangentU ip w) (tangentV ip w) (tangentU ip y) (tangentV ip y)) := by
  have he := forceD_curve ha (U:=fun t : ℝ => fastProfile ip (t • w))
    (V:=fun t : ℝ => slowProfile ip (t • w))
    (Y:=fun t : ℝ => fderiv ℝ (fastProfile ip) (t • w) y)
    (Z₁:=fun t : ℝ => fderiv ℝ (slowProfile ip) (t • w) y)
    (by rw [zero_smul,fast_zero W]) (by rw [zero_smul,slow_zero W])
    (fast_ray W w) (slow_ray ip w) (tangent_ray (fast_regular W) w y) (tangent_ray (slow_regular ip) w y)
  rw [zero_smul] at he
  have hh := avgCLM.hasFDerivAt.comp_hasDerivAt 0 he
  have heq := hh.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    ((ray_limit w).eventually (tangent_balance W y)))
  rw [map_sub,sub_eq_zero] at heq
  exact heq.symm

lemma height_bend (ha : admissible p) (W : Domain ip B m) (w y : X) :
    hessian ip w y =
    -avg (bend p (tangentU ip w) (tangentV ip w) (tangentU ip y) (tangentV ip y)) := by
  let L := ContinuousLinearMap.apply ℝ ℝ y
  have hn := L.hasFDerivAt.comp_hasDerivAt 0 (zero_ray (normal_regular W) w)
  have hv := (avgCLM.hasFDerivAt.comp_hasDerivAt 0 (tangent_ray (slow_regular ip) w y)).const_sub
    (avg y)
  rw [← mean_bend ha W]
  refine hn.unique (hv.congr_of_eventuallyEq ?_)
  filter_upwards [(ray_limit w).eventually ((slow_regular ip).eventually (by simp))] with t ht
  exact normal_formula ip (ht.differentiableAt (by norm_num)) y

end FoldExit.Curvature
