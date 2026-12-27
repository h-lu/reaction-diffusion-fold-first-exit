module

public import Solution.Homogeneous.FlatPath

@[expose] public section

/-! # Actions of the four reaction derivatives on arbitrary PDE directions -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Homogeneous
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

def axis (j : ℕ) : X := lp.single 2 j (1:ℝ)

lemma axis_apply (j k : ℕ) : axis j k = if k = j then 1 else 0 := by
  by_cases hj : k = j
  · subst k
    simp [axis]
  simp [axis,hj]

lemma axis_norm (j : ℕ) : ‖axis j‖ = 1 := by rw [axis,lp.norm_single (by norm_num),norm_one]

lemma axis_Q (hj : 0 < j) : Q (axis j) = axis j := by
  rw [Q,show avg (axis j) = 0 by simp [avg,axis_apply,hj.ne],flat_zero,sub_zero]

lemma constant_pack (hl : 0 < p.L) (c : ℝ) (w : X) :
    bundle (analysis p fun x => c*value p w x) = c • w :=
  Memory.pack hl (fun x _ => (value_smul p c w x).symm)

lemma flat_fv (hl : 0 < p.L) (hs : safe p 0 (flat a) (flat b)) (w : X) :
    fastV p 0 (flat a) (flat b) w = dy p.f (a,b,0) • w := by
  rw [fastV,fderiv_F_v hl 0 hs,proj_zero]
  simp only [Spectral.value_flat]
  exact constant_pack hl _ _

lemma flat_gu (hl : 0 < p.L) (hs : safe p 0 (flat a) (flat b)) (w : X) :
    fderiv ℝ (fun u => FoldExit.G p 0 0 u (flat b)) (flat a) w = Q (dx p.g (a,b,0) • w) := by
  rw [fderiv_G_u hl 0 hs,proj_zero]
  simp only [Spectral.value_flat]
  exact congrArg Q (constant_pack hl _ _)

lemma flat_gv (hl : 0 < p.L) (hs : safe p 0 (flat a) (flat b)) (w : X) :
    fderiv ℝ (fun v => FoldExit.G p 0 0 (flat a) v) (flat b) w = Q (dy p.g (a,b,0) • w) := by
  rw [fderiv_G_v hl 0 hs,proj_zero]
  simp only [Spectral.value_flat]
  exact congrArg Q (constant_pack hl _ _)

end FoldExit.Homogeneous
