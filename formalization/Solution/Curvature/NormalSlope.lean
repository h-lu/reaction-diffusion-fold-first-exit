module

public import Solution.Curvature.ClockDerivative

@[expose] public section

/-! # First variation of the terminal normal and of the time differential -/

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

def along (b : ℝ) (w : X) (t : ℝ) := flat b+Q (t • w)

lemma along_zero (b : ℝ) (w : X) : along b w 0 = flat b := by
  rw [along,zero_smul,← QCLM_eq_Q,map_zero,add_zero]

lemma field_ray (P : Linearized W (flat B.b)) (w : X) :
    HasDerivAt (fun t => (orbit m (along B.b w t)).v) (fieldD P w) 0 := by
  have hd := (flat_member W).field_variation P
  have he : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const w
  have hf : HasFDerivAt (fun y => (orbit m (flat B.b+Q y)).v) (fieldD P)
      ((0:ℝ) • w) := by rw [zero_smul]; exact hd
  exact hf.comp_hasDerivAt (l:=fun y => (orbit m (flat B.b+Q y)).v)
    (f:=fun t : ℝ => t • w) 0 he

lemma normal_slope (ha : admissible p) (P : Linearized W (flat B.b)) (w : X) :
    Tendsto (fun t : ℝ => t⁻¹ • (normal ip (orbit m (along B.b w t))-avgCLM))
      (𝓝[≠] (0:ℝ)) (𝓝 (hessian ip (fieldD P w))) := by
  have h₀ : (orbit m (along B.b w 0)).v = 0 := by rw [along_zero]; exact central_field W
  have hh : DifferentiableAt ℝ (fderiv ℝ (graph ip).height) (orbit m (along B.b w 0)).v := by
    rw [h₀]; exact normal_regular W
  have he := hh.hasFDerivAt.comp_hasDerivAt (l:=fderiv ℝ (graph ip).height)
    (f:=fun t => (orbit m (along B.b w t)).v) 0 (field_ray P w)
  rw [h₀] at he
  have ht := he.tendsto_slope_zero
  simp only [Function.comp_apply,zero_add,h₀,flat_normal ha W] at ht
  exact ht

lemma clock_slope (ha : admissible p) (P : Linearized W (flat B.b)) (w : X)
    (hv : Tendsto (fun t => (derivative B m (along B.b w t) (Y t)).2.1)
      (𝓝[≠] (0:ℝ)) (𝓝 (derivative B m (flat B.b) y).2.1)) :
    Tendsto (fun t => t⁻¹ * (derivative B m (along B.b w t) (Y t)).1)
      (𝓝[≠] (0:ℝ)) (𝓝 (hessian ip (fieldD P w) (derivative B m (flat B.b) y).2.1)) := by
  refine (apply_limit (normal_slope ha P w) hv).congr' ?_
  filter_upwards [((ray_limit w).eventually (flat_member W).near).filter_mono nhdsWithin_le_nhds]
    with t ht
  exact congrArg (t⁻¹ * ·) (clock_formula ht (Y t)).symm

end FoldExit.Curvature
