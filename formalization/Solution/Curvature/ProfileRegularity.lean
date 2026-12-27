module

public import Solution.Curvature.FoldProfiles

public section

/-! # Smoothness needed along the minimum and the fast null vector -/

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

lemma mean_regular (ip : IncomingParams p) : ContDiffAt ℝ 2 (slowMean ip) 0 := by
  have hz : ‖QCLM 0‖ < ip.rp.fc.Z_c := by rw [map_zero,norm_zero]; exact ip.rp.fc.hZ_pos
  have hf : ContDiffAt ℝ 2 (Sensitivity.minimum ip) (QCLM 0) :=
    (hgt_min_contDiffAt ip.rp.fc 0 hz).of_le (by norm_num)
  exact hf.comp 0 QCLM.contDiff.contDiffAt

lemma slow_regular (ip : IncomingParams p) : ContDiffAt ℝ 2 (slowProfile ip) 0 :=
  (Geometry.flatCLM.contDiff.contDiffAt.comp 0 (mean_regular ip)).add
    QCLM.contDiff.contDiffAt

lemma pair_regular (W : Domain ip B m) : ContDiffAt ℝ 2 (pair ip) 0 :=
  ((profile_curve W (near_projection ip).self_of_nhds).2.2.1.comp 0
    QCLM.contDiff.contDiffAt).prodMk (slow_regular ip)

lemma profile_data (W : Domain ip B m) (hv : ‖QCLM v‖ < (graph ip).Z) :
    invariantAt p 0 (graph ip) (fastMean ip v) (slowProfile ip v) ∧
    speed p 0 (graph ip) (fastMean ip v) (slowProfile ip v) = 0 ∧
    deriv (fun s => speed p 0 (graph ip) s (slowProfile ip v)) (fastMean ip v) = 0 := by
  have hc := profile_curve W hv
  have h₁ := hc.2.2.2 _ hc.1
  have hs : speed p 0 (graph ip) (fastMean ip v) (slowProfile ip v) = 0 := h₁.2.1
  refine ⟨(W.chart.2.2.2.2.2.2 _ h₁.1 _ hc.1).1,hs,?_⟩
  refine (speed_deriv_a_eq ip.rp.fc 0 (v:=slowProfile ip v) (a:=fastMean ip v) hc.1 h₁.1 hs).trans ?_
  rw [slow_projection,fastMean,hc.2.1,mul_zero]

lemma surface_regular (W : Domain ip B m) :
    ContDiffAt ℝ 5 (surface (graph ip)) (pair ip 0) :=
  (profile_data W (near_projection ip).self_of_nhds).1.2.2.2.2.1

lemma fast_regular (W : Domain ip B m) : ContDiffAt ℝ 2 (fastProfile ip) 0 :=
  ((surface_regular W).of_le (by norm_num : (2:WithTop ℕ∞) ≤ 5)).comp 0 (pair_regular W)

lemma null_regular (W : Domain ip B m) : DifferentiableAt ℝ (nullProfile ip) 0 :=
  (((surface_regular W).fderiv_right (by norm_num : (2:WithTop ℕ∞)+1 ≤ 5)).comp 0
    (pair_regular W)).differentiableAt (by norm_num) |>.clm_apply (differentiableAt_const _)

lemma null_zero (W : Domain ip B m) : nullProfile ip 0 = flat 1 := by
  have hi := (profile_data W (near_projection ip).self_of_nhds).1
  rw [fast_mean_zero W,slow_zero W] at hi
  have hd : DifferentiableAt ℝ (surface (graph ip)) (0,0) :=
    hi.2.2.2.2.1.differentiableAt (by norm_num)
  have he : (fun a => (graph ip).U a 0) = flat := by
    funext a
    change flat a+graphFluct p ip.rp.fc.fb.hL ip.rp.fc.fb.gp 0 a 0 = flat a
    have h := graphFluct_flat ip.rp.fc.fb.hL ip.rp.fc.fb.gp 0 a 0
      (by simpa using ip.rp.fc.fb.gp.hR_pos)
    rw [flat_zero] at h
    rw [h,add_zero]
  rw [nullProfile,pair_zero W]
  exact (surface_a hd).symm.trans (by rw [he]; exact (Geometry.flatCLM.hasFDerivAt (x:=(0:ℝ))).hasDerivAt.deriv)

end FoldExit.Curvature
