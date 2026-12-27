module

public import Solution.Curvature.CurvatureSupport

public section

/-! # Conservation of mean and the derivative of the stopping time -/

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

lemma derivative_eq (hw : Member W w) (P : Linearized W w) : derivative B m w = baseD P :=
  (hw.base_variation P).fderiv

lemma field_mean (hw : Member W w) (P : Linearized W w) (y : X) :
    avg (fieldD P y) = -timeD P y := by
  have hh := avgCLM.hasFDerivAt.comp (0:X) (hw.field_variation P)
  have ht := (hw.time_variation P).const_sub B.b
  have he : avgCLM ∘ (fun y => (orbit m (w+Q y)).v) =ᶠ[𝓝 (0:X)]
      (fun y => B.b-(orbit m (w+Q y)).T) := by
    filter_upwards [hw.near] with y hy
    exact (reduced_avg hy.red (right_mem_Icc.mpr hy.time.1.le)).trans
      (congrArg (·-(orbit m (w+Q y)).T) hy.mean)
  exact DFunLike.congr_fun (hh.unique (ht.congr_of_eventuallyEq he)) y

lemma clock_formula (hw : Member W w) (y : X) :
    (derivative B m w y).1 =
      (normal ip (orbit m w)-avgCLM) (derivative B m w y).2.1 := by
  obtain ⟨P⟩ := hw.linearized
  rw [derivative_eq hw P]
  change timeD P y = normal ip (orbit m w) (fieldD P y) - avg (fieldD P y)
  rw [field_mean hw P,hw.tangent_plane P,zero_sub,neg_neg]

lemma central_response (ha : admissible p) (W : Domain ip B m) (y : X) (hj : 0 < j) :
    (derivative B m (flat B.b) y).2.1 j = gain ip B m j*y j := by
  obtain ⟨P⟩ := (flat_member W).linearized
  rw [derivative_eq (flat_member W) P]
  change fieldD P y j = _
  rw [field_zero ha,central_final,Q_apply,ite_eq_right hj.ne']

lemma flat_normal (ha : admissible p) (W : Domain ip B m) :
    fderiv ℝ (graph ip).height 0 = avgCLM := by
  ext1 y
  exact normal_zero ha W y

end FoldExit.Curvature
