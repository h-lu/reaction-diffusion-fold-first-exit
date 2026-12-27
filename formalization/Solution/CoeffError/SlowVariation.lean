module

public import Solution.CoeffError.ContactDirections

public section

/-! # Source slope comparison via the unprojected derivative -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.CoeffError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.Recovery
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t : ℝ} {x : Input} {w y v u : X} {z z' : Contact}

lemma slow_lip (H : OperatorWindow ip) (n : ℕ) {u' v' w' : X}
    (hu : ‖u‖ < ip.R_inc) (hv : ‖v‖ < ip.R_inc)
    (hu' : ‖u'‖ < ip.R_inc) (hv' : ‖v'‖ < ip.R_inc)
    (hw : ‖w'‖ ≤ 5/4) (hd : ‖u-u'‖ ≤ C) (he : ‖v-v'‖ ≤ C) (hf : ‖w-w'‖ ≤ M) :
    ‖fderiv ℝ (fun x => G p n 0 x v) u w - fderiv ℝ (fun x => G p n 0 x v') u' w'‖ ≤
      H.Gbound*M + H.Gbound*C*(5/4) := by
  let L := fderiv ℝ (fun x => G p n 0 x v) u
  apply (norm_sub_le_norm_sub_add_norm_sub _ (L w') _).trans
  refine add_le_add ?_ ?_
  · unfold L
    rw [← map_sub]
    exact H.slow_derivative n hu hv hf
  have hp := (H.slow n).lip _ _ (joint_zero_mem hu hv) (joint_zero_mem hu' hv')
  have hc := (norm_nonneg _).trans hd
  have hh : ‖((0:ℝ),u,v)-((0:ℝ),u',v')‖ ≤ C := by
    simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero]
    exact max_le hc (max_le hd he)
  change ‖fderiv ℝ (fun x => jointSlow p n (0,x,v)) u w' -
    fderiv ℝ (fun x => jointSlow p n (0,x,v')) u' w'‖ ≤ _
  rw [partial_fast (H.slow n) hu hv,partial_fast (H.slow n) hu' hv',
    ← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hp.trans (mul_le_mul_of_nonneg_left hh H.hG.le)) ?_
      (norm_nonneg _) (mul_nonneg H.hG.le hc))
  simpa [Prod.norm_def] using hw

lemma slope_gap (H : OperatorWindow ip) (h : Setup ip B m E b θ I) (l : ℕ) :
    ∃ K > (0:ℝ), ∀ n x, x ∈ ball p B → let z := contact p n m x
      let z' := contact p 0 m x
      ∀ {C M : ℝ}, DataGap ip n 0 z z' C → ‖nullAt ip n z-nullAt ip 0 z'‖ ≤ M →
      ‖slopeAt ip n z - slopeAt ip 0 z'‖ ≤ H.Gbound*M + H.Gbound*C*(5/4) + K/q p n^l := by
  obtain ⟨K,hK,hb⟩ := smooth_slope h (0+2*l)
  refine ⟨K,hK,?_⟩
  intro n x hx z z' C M hd he
  have ht := tangents h n hx
  have ht' := tangents h 0 hx
  have h₁ := contact_equilibrium (input_red h.H n hx)
  have h₂ := contact_equilibrium (input_red h.H 0 hx)
  have hu := (norm_sub_rev _ _).trans_le hd.fast.norm
  have hv := (norm_sub_rev _ _).trans_le hd.slow.norm
  rw [ht.slope,ht'.slope]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (slow_lip H n h₁.fast h₁.slow h₂.fast h₂.slow ht'.size hu hv he) ?_)
  rw [norm_sub_rev]
  have hl := (gain_tail (k := 0) (l := l) (hb 0 x hx).1 n).norm
  rw [high,fderiv_G_u ip.rp.fc.fb.hL 0 ht'.safe,proj_zero] at hl
  rw [fderiv_G_u ip.rp.fc.fb.hL 0 ht'.safe,fderiv_G_u ip.rp.fc.fb.hL n ht'.safe,proj_zero]
  exact hl

end FoldExit.CoeffError
