module

public import Solution.Sensitivity.MovingContact

@[expose] public section

/-! # The height derivative annihilates the terminal field variation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sensitivity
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
variable {W : Domain ip B m}

abbrev normal (ip : IncomingParams p) (z : Contact) := fderiv ℝ (graph ip).height z.v

lemma Member.transverse (hw : Member W w) : normal ip (orbit m w) (orbit m w).V < 0 :=
  hw.simple.2.2.2.2.1

lemma Member.normal_diff (hw : Member W w) :
    HasFDerivAt (graph ip).height (normal ip (orbit m w)) (orbit m w).v := by
  suffices h : DifferentiableAt ℝ (graph ip).height (orbit m w).v from h.hasFDerivAt
  by_contra h
  have hv := hw.transverse
  simp [normal,fderiv_zero_of_not_differentiableAt h] at hv

lemma perturb_approaches (w : X) : Tendsto (fun y => w+Q y) (𝓝 (0:X)) (𝓝 w) := by
  simp only [← QCLM_eq_Q]
  simpa using (QCLM.continuous.tendsto (0:X)).const_add w

lemma Member.normal_variation (hw : Member W w) :
    HasFDerivAt (fun y => normal ip (orbit m w) (orbit m (w+Q y)).v) (0 : X →L[ℝ] ℝ) (0:X) := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  have hc := terminalCost_pos W
  have ha := hw.normal_diff.isLittleO.bound (div_pos he hc)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp ha
  filter_upwards [hw.near,small_cost (0:X) (terminalCost ip W.M) hδ] with y hy ht
  have hv := terminal_bound hy hw
  rw [add_sub_cancel_left] at hv
  rw [sub_zero] at ht
  have h₁ := hv.trans (mul_le_mul_of_nonneg_left (norm_Q_le _) hc.le)
  have h₂ := hb (a:=(orbit m (w+Q y)).v) (by
    rw [Metric.mem_ball,dist_eq_norm]
    exact h₁.trans_lt ht)
  simp only [mem_ofPred_eq,hy.red.2.2.2.2.2.1,hw.red.2.2.2.2.2.1,sub_self,
    zero_sub,norm_neg,map_sub] at h₂
  simp only [show Q 0 = 0 by rw [← QCLM_eq_Q,map_zero],add_zero,sub_zero,
    zero_apply]
  refine (h₂.trans (mul_le_mul_of_nonneg_left h₁ (div_pos he hc).le)).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']

lemma Member.corrected_variation (hw : Member W w) (P : Linearized W w) :
    HasFDerivAt (fun y => (orbit m (w+Q y)).v-(orbit m (w+Q y)).T • (orbit m w).V)
      (P.final.comp QCLM) (0:X) := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  filter_upwards [hw.near,(perturb_approaches w).eventually (hw.moving_tangent P he)]
    with y hy ht
  have hv := ht hy
  rw [add_sub_cancel_left] at hv
  simp only [show Q 0 = 0 by rw [← QCLM_eq_Q,map_zero],add_zero,sub_zero,
    ContinuousLinearMap.comp_apply,QCLM_eq_Q]
  rw [sub_smul] at hv
  convert hv.trans (mul_le_mul_of_nonneg_left (norm_Q_le _) he.le) using 2
  abel

end FoldExit.Sensitivity
