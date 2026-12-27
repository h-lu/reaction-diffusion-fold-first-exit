module

public import Solution.Curvature.AxisInputs

@[expose] public section

/-! # Linear variation of the time differential along an entrance eigenmode -/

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
variable {θ : ℝ} {I : Leakage.Branch} {H : Setup ip B m E b θ I}

lemma response_ray (H : Setup ip B m E b θ I) (hr : B.δ < W.radius)
    (hj : 0 < j) (hr' : 0 ≤ B.r) (hd : 0 < B.δ) (hv : Tendsto Y (𝓝[≠] 0) (𝓝 y)) :
    Tendsto (fun t => derivative B m (along B.b (axis j) t) (Y t))
      (𝓝[≠] (0:ℝ)) (𝓝 (derivative B m (flat B.b) y)) := by
  have hc : Continuous (entryRay p B.b j) := by unfold entryRay; fun_prop
  have hi := entry_ray_near p B hj hr' hd
  have ht := ball_response_eventually H hr (hi.filter_mono nhdsWithin_le_nhds)
    hi.self_of_nhds ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) hv
  simpa only [entry_down H.hh hj,along_zero] using ht

def weightAt (ip : IncomingParams p) (B : Box) (m : Family) (j : ℕ) :=
  curvature p j*(gain ip B m j)^2

theorem axis_slope_limit (ha : admissible p) (H : Setup ip B m E b θ I)
    (hr : B.δ < W.radius) (hj : 0 < j) (hr' : 0 ≤ B.r) (hd : 0 < B.δ)
    (hv : Tendsto Y (𝓝[≠] 0) (𝓝 y)) :
    Tendsto (fun t => t⁻¹*(derivative B m (along B.b (axis j) t) (Y t)).1)
      (𝓝[≠] (0:ℝ)) (𝓝 (-(2*weightAt ip B m j)*y j/q p j)) := by
  obtain ⟨P⟩ := (flat_member W).linearized
  have h := response_ray H hr hj hr' hd hv
  have hf : Continuous (fun u : Exit => u.2.1) := by fun_prop
  have ht := clock_slope ha P (axis j) (Y:=Y) (y:=y) ((hf.tendsto _).comp h)
  rw [field_axis ha P hj,map_smul,smul_apply,smul_eq_mul,axis_bend ha W hj,
    central_response ha W _ hj] at ht
  convert ht using 2
  unfold weightAt
  ring

lemma weight_nonzero (hl : 0 < p.L) (ip : IncomingParams p) (B : Box) (m : Family) :
    ∀ᶠ j in atTop, weightAt ip B m j ≠ 0 :=
  (curvature_nonzero hl).mono fun j hj => mul_ne_zero hj (pow_ne_zero _
    (gain_pos ip B m j).ne')

end FoldExit.Curvature
