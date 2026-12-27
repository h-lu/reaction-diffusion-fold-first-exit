module

public import Solution.Curvature.MeanIdentity

@[expose] public section

/-! # Stationary profiles at the minimum, parametrized by the free slow field -/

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

def slowMean (ip : IncomingParams p) (v : X) := minimum ip (QCLM v)
def fastMean (ip : IncomingParams p) (v : X) := (graph ip).fold (QCLM v)
def slowProfile (ip : IncomingParams p) (v : X) := Geometry.flatCLM (slowMean ip v)+QCLM v
def pair (ip : IncomingParams p) (v : X) := (fastMean ip v,slowProfile ip v)
def fastProfile (ip : IncomingParams p) (v : X) := surface (graph ip) (pair ip v)
def nullProfile (ip : IncomingParams p) (v : X) :=
  fderiv ℝ (surface (graph ip)) (pair ip v) (1,0)

lemma slow_average (ip : IncomingParams p) (v : X) :
    avg (slowProfile ip v) = slowMean ip v := by
  change avgCLM (Geometry.flatCLM (slowMean ip v)+QCLM v) = _
  rw [map_add,QCLM_eq_Q]
  exact (congrArg₂ (·+·) (avg_flat _) (avg_Q _)).trans (add_zero _)

lemma slow_projection (ip : IncomingParams p) (v : X) : Q (slowProfile ip v) = QCLM v := by
  rw [Q,slow_average,slowProfile,Geometry.flatCLM_apply,add_sub_cancel_left]

lemma fast_mean_zero (W : Domain ip B m) : fastMean ip 0 = 0 := by
  rw [fastMean,map_zero,W.chart.2.2.2.1]

lemma slow_mean_zero (W : Domain ip B m) : slowMean ip 0 = 0 := by
  rw [slowMean,Sensitivity.minimum,map_zero,W.chart.2.2.2.1,W.chart.2.2.2.2.1]

lemma slow_zero (W : Domain ip B m) : slowProfile ip 0 = 0 := by
  rw [slowProfile,slow_mean_zero W,map_zero,map_zero,zero_add]

lemma pair_zero (W : Domain ip B m) : pair ip 0 = 0 := by
  rw [pair,slow_zero W,fast_mean_zero W]; rfl

lemma fast_zero (W : Domain ip B m) : fastProfile ip 0 = 0 := by
  rw [fastProfile,pair_zero W]
  exact Memory.zero_surface ip.rp.fc

lemma near_projection (ip : IncomingParams p) :
    ∀ᶠ v in 𝓝 (0:X), ‖QCLM v‖ < (graph ip).Z :=
  QCLM.continuous.continuousAt.norm.eventually (gt_mem_nhds
    (by rw [map_zero,norm_zero]; exact ip.rp.fc.hZ_pos : ‖QCLM 0‖ < (graph ip).Z))

lemma profile_curve (W : Domain ip B m) (hv : ‖QCLM v‖ < (graph ip).Z) :
    minCurve p 0 (graph ip) (QCLM v) :=
  W.chart.2.2.2.2.2.1 _ (proj_zero _) (by rw [QCLM_eq_Q,avg_Q]) hv

end FoldExit.Curvature
