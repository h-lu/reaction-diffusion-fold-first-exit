module

public import Solution.Curvature.FoldBalances

@[expose] public section

/-! # First variation of the stationary equations at the homogeneous minimum -/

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

abbrev tangentU (ip : IncomingParams p) := fderiv ℝ (fastProfile ip) 0
abbrev tangentV (ip : IncomingParams p) := fderiv ℝ (slowProfile ip) 0

lemma ray_limit (w : X) : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 (0:X)) := by
  simpa only [zero_smul] using (show Continuous (fun t : ℝ => t • w) by fun_prop).tendsto 0

lemma fast_ray (W : Domain ip B m) (w : X) :
    HasDerivAt (fun t : ℝ => fastProfile ip (t • w)) (tangentU ip w) 0 :=
  zero_ray ((fast_regular W).differentiableAt (by norm_num)) w

lemma slow_ray (ip : IncomingParams p) (w : X) :
    HasDerivAt (fun t : ℝ => slowProfile ip (t • w)) (tangentV ip w) 0 :=
  zero_ray ((slow_regular ip).differentiableAt (by norm_num)) w

lemma tangent_lap (ha : admissible p) (W : Domain ip B m) (w : X) :
    lap p (tangentU ip w) (tangentV ip w) := by
  have hu := fast_ray W w
  have hv := slow_ray ip w
  have hf := force_curve ha (U:=fun t : ℝ => fastProfile ip (t • w))
    (V:=fun t : ℝ => slowProfile ip (t • w))
    (by rw [zero_smul,fast_zero W]) (by rw [zero_smul,slow_zero W]) hu hv
  intro j
  have h₁ := (coordCLM j).hasFDerivAt.comp_hasDerivAt 0 hf.neg
  rw [neg_neg] at h₁
  have h₂ := ((coordCLM j).hasFDerivAt.comp_hasDerivAt 0 hu).const_mul (-μ p j)
  exact h₁.unique (h₂.congr_of_eventuallyEq
    (((ray_limit w).eventually (near_projection ip)).mono fun _ hx => profile_lap W hx j))

lemma tangentV_mean (ha : admissible p) (W : Domain ip B m) (w : X) :
    avg (tangentV ip w) = 0 := by
  have h := tangent_lap ha W w 0
  rwa [mu_zero,neg_zero,zero_mul] at h

lemma tangentV_eq (ha : admissible p) (W : Domain ip B m) (w : X) :
    tangentV ip w = Q w := by
  have he := QCLM.hasFDerivAt.comp_hasDerivAt 0 (slow_ray ip w)
  have hf : HasDerivAt (fun t : ℝ => QCLM (t • w)) (QCLM w) 0 := by
    simpa only [one_smul] using! QCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) ((hasDerivAt_id' (0:ℝ)).smul_const w)
  have hg : QCLM (tangentV ip w) = QCLM w := he.unique
    (hf.congr_of_eventuallyEq (Eventually.of_forall fun t =>
      (QCLM_eq_Q _).trans (slow_projection ip _)))
  rwa [QCLM_eq_Q,QCLM_eq_Q,show Q (tangentV ip w) = tangentV ip w-flat (avg (tangentV ip w)) from rfl,tangentV_mean ha W,flat_zero,sub_zero] at hg

end FoldExit.Curvature
