module

public import Solution.Incoming.ReducedExpansion

@[expose] public section

/-! # Forcing of the stable direction at the reduced contact -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {n : ℕ}
    {v w : X} {b c σ M θ s t d : ℝ} {z : Contact} {J : LagRates}

lemma fluct_derivative (fc : FoldChartParams p) (n : ℕ) (a : ℝ)
    (hv : ‖v‖ < fc.fb.gp.R_g) (V : X) :
    let W := fderiv ℝ ((buildChart fc n).fluct a) v V
    proj n W = W ∧ avg W = 0 ∧ ‖W‖ ≤ fc.fb.gp.C_v * ‖V‖ := by
  let g := buildChart fc n
  have hd : DifferentiableAt ℝ (g.fluct a) v :=
    ((contDiffAt_graphFluct_five fc.fb.hL fc.fb.gp n a hv).comp
      (f := fun w : X => (a,w)) v (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)
  have he : (projCLM n ∘ g.fluct a) =ᶠ[𝓝 v] g.fluct a := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hv)] with y hy
    rw [Function.comp_apply,projCLM_eq_proj]
    exact proj_graphFluct fc.fb.hL fc.fb.gp n a hy
  have hz : (avgCLM ∘ g.fluct a) =ᶠ[𝓝 v] fun _ => (0:ℝ) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hv)] with y hy
    exact avg_graphFluct fc.fb.hL fc.fb.gp n a hy
  have hp := ((projCLM n).hasFDerivAt.comp v hd.hasFDerivAt).fderiv
  have ha := (avgCLM.hasFDerivAt.comp v hd.hasFDerivAt).fderiv
  rw [he.fderiv_eq] at hp
  rw [hz.fderiv_eq,fderiv_const_apply] at ha
  have hl : ‖fderiv ℝ (g.fluct a) v‖ ≤ fc.fb.gp.C_v := by
    apply norm_fderiv_le_of_lip' ℝ fc.fb.gp.hC_v_pos.le
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hv)] with y hy
    exact graphFluct_lipschitz_v _ _ n a hy hv
  refine ⟨?_,congrArg (fun L : X →L[ℝ] ℝ => L V) ha.symm,
    (ContinuousLinearMap.le_opNorm _ V).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))⟩
  have hx := congrArg (fun L : X →L[ℝ] X => L V) hp.symm
  change projCLM n (fderiv ℝ (g.fluct a) v V) = _ at hx
  rwa [projCLM_eq_proj] at hx

def forcingAt (p : Model) (n : ℕ) (g : Chart) (z : Contact) :=
  F₁ p n (resting g z) z.v - fderiv ℝ (g.fluct (critical g z)) z.v z.V

lemma ReducedWindow.contact_low (h : ReducedWindow ip D n b c σ z w) :
    let g := buildChart ip.rp.fc n
    g.low z.v = critical g z :=
  (h.red.2.2.1 _ (right_mem_Icc.mpr h.red.1.le)).2.2.2.2.2.1 h.red.2.2.2.2.2.1

lemma ReducedWindow.contact_graph (h : ReducedWindow ip D n b c σ z w) :
    let g := buildChart ip.rp.fc n
    ‖resting g z‖ < ip.R_inc := by
  intro g
  rw [resting,← h.contact_low]
  exact (h.field _ (right_mem_Icc.mpr h.red.1.le)).graph

lemma ReducedWindow.contact_forcing (h : ReducedWindow ip D n b c σ z w) :
    let g := buildChart ip.rp.fc n
    let F := forcingAt p n g z
    proj n F = F ∧ transverse g (critical g z) z.v F = drift p n g z (critical g z) := by
  intro g F
  have hf := h.field z.T (right_mem_Icc.mpr h.red.1.le)
  obtain ⟨hp,ha,_⟩ := fluct_derivative (v := z.v) ip.rp.fc n (critical g z) hf.graph_radius z.V
  have hs : safe p 0 (resting g z) z.v := ip.hsafe_ball 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ h.contact_graph hf.small
  constructor
  · unfold F forcingAt
    rw [← projCLM_eq_proj,map_sub,projCLM_eq_proj,projCLM_eq_proj,hp,F₁,
      deriv_F_e ip.rp.fc.fb.hL n hs,proj_idem]
  have he : source p n g (critical g z) z.v = slow p n g z.v := by rw [← h.contact_low]; rfl
  unfold F forcingAt drift transverse
  rw [he,sub_add_cancel,show ∀ x y : X, avg (x-y) = avg x-avg y from fun _ _ => rfl,ha,sub_zero,resting,sub_right_comm]

end FoldExit.Incoming
