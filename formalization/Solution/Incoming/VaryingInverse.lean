module

public import Solution.Incoming.LinearLip
public import Solution.Incoming.TrackingHgt

public section

/-! # Continuity of the elliptic inverse along a moving branch -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

lemma partial_mean_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} {v : ℝ → X} {a : ℝ → ℝ} (hv : ContinuousOn v S) (ha : ContinuousOn a S)
    (f : ℝ → X → E)
    (hd : ∀ t ∈ S, ContDiffAt ℝ 5 (fun q : ℝ × X => f q.1 q.2) (a t,v t)) :
    ContinuousOn (fun t => deriv (fun u => f u (v t)) (a t)) S := by
  let H := fun q : ℝ × X => f q.1 q.2
  have hc : ContinuousOn (fun t => fderiv ℝ H (a t,v t) (1,0)) S := fun t ht =>
    ContinuousAt.comp_continuousWithinAt
      (g := fun q : ℝ × X => fderiv ℝ H q (1,0)) (f := fun s : ℝ => (a s,v s))
      (((hd t ht).fderiv_right
        (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 5)).continuousAt.clm_apply continuousAt_const)
      ((ha.prodMk hv) t ht)
  refine hc.congr ?_
  intro t ht
  exact (HasFDerivAt.comp_hasDerivAt (l := H) (a t)
    ((hd t ht).differentiableAt (by norm_num)).hasFDerivAt
    ((hasDerivAt_id (a t)).prodMk (hasDerivAt_const (a t) (v t)))).deriv

lemma partial_reaction_continuous {S : Set ℝ} {v u : ℝ → X}
    (hu : ContinuousOn u S) (hv : ContinuousOn v S) (f : ℝ → X → X → X)
    (hd : ∀ t ∈ S, ContDiffAt ℝ ∞
      (fun q : ℝ × X × X => f q.1 q.2.1 q.2.2) (0,u t,v t)) :
    ContinuousOn (fun t => deriv (fun e => f e (u t) (v t)) 0) S ∧
    ContinuousOn (fun t => fderiv ℝ (fun y => f 0 y (v t)) (u t)) S := by
  let H := fun q : ℝ × X × X => f q.1 q.2.1 q.2.2
  let emb : X →L[ℝ] (ℝ × X × X) :=
    (0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] X))
  have harg : ContinuousOn (fun t => ((0:ℝ),u t,v t)) S :=
    continuousOn_const.prodMk (hu.prodMk hv)
  have hdf : ContinuousOn (fun t => fderiv ℝ H (0,u t,v t)) S := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (f := fun t => ((0:ℝ),u t,v t))
      (g := fun y => fderiv ℝ H y)
      ((hd t ht).fderiv_right (by simp : (1:WithTop ℕ∞) + 1 ≤ ∞)).continuousAt (harg t ht)
  constructor
  · refine (hdf.clm_apply (continuousOn_const (c := ((1:ℝ), (0:X), (0:X))))).congr ?_
    intro t ht
    exact (HasFDerivAt.comp_hasDerivAt (l := H) 0
      ((hd t ht).differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 (u t,v t)))).deriv
  · have hc : ContinuousOn (fun t => (fderiv ℝ H (0,u t,v t)).comp emb) S :=
      ((ContinuousLinearMap.compL ℝ X (ℝ × X × X) X).flip emb).continuous.comp_continuousOn hdf
    refine hc.congr ?_
    intro t ht
    exact (((hd t ht).differentiableAt (by simp)).hasFDerivAt.comp
      (g := H) (f := fun y : X => ((0:ℝ), y, v t)) (u t)
      ((hasFDerivAt_const (0:ℝ) _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)))).fderiv

variable {p : Model} {n : ℕ} {S : Set ℝ} {v ξ : ℝ → X}
private lemma stable_continuous (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a : ℝ → ℝ} (ha : ∀ t ∈ S, |a t| < gp.A_g) (hv : ∀ t ∈ S, ‖v t‖ < gp.V_g)
    (hξ : ContinuousOn ξ S)
    (hUa : ContinuousOn (fun t => deriv (fun b => graphU p hL gp n b (v t)) (a t)) S)
    (hFu : ContinuousOn (fun t => fderiv ℝ (fun y => F p n 0 y (v t))
      (graphU p hL gp n (a t) (v t))) S) :
    ContinuousOn (fun t => solveStableNeg1 hL gp n (a t) (v t) (ξ t)) S := by
  let U := fun t => deriv (fun b => graphU p hL gp n b (v t)) (a t)
  let F' := fun t => fderiv ℝ (fun y => F p n 0 y (v t)) (graphU p hL gp n (a t) (v t))
  let C := 2 * (1 + (9/4:ℝ) * (μ p 1)⁻¹)
  intro t ht
  let H := fun s =>
    2 * (μ p 1)⁻¹ * ((9/4) * ‖F' s - F' t‖ + (gp.C₁ * gp.R_g) * ‖U s - U t‖) * (C * ‖ξ t‖) +
    C * ‖ξ s - ξ t‖ + 2 * (μ p 1)⁻¹ * ‖ξ t‖ * ‖U s - U t‖
  have hf : ContinuousWithinAt F' S t := hFu t ht
  have hu : ContinuousWithinAt U S t := hUa t ht
  have hξ' := hξ t ht
  have hc : ContinuousWithinAt H S t := by unfold H; fun_prop
  have h0 : H t = 0 := by simp [H]
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [h0] using hc.tendsto)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact solveStableNeg1_lip hL gp n (ha s hs) (hv s hs) (ha t ht) (hv t ht)

lemma solveLin_continuous (fc : FoldChartParams p) (n : ℕ)
    (hv : ContinuousOn v S) (hξ : ContinuousOn ξ S)
    (hon : ∀ t ∈ S, onLower p n (buildChart fc n) (v t))
    (hh : ∀ t ∈ S, 0 < (buildChart fc n).height (v t))
    (hF : ContinuousOn (fun t => fderiv ℝ (fun y => F p n 0 y (v t))
      ((buildChart fc n).lower (v t))) S) :
    ContinuousOn (fun t => solveLin fc n (v t) (ξ t)) S := by
  let g := buildChart fc n
  let gp := fc.fb.gp
  let a := fun t => g.low (v t)
  have ha : ContinuousOn a S := fun t ht =>
    ((hon t ht).2.2.2.2.2.2 (hh t ht)).2.1.continuousAt.comp_continuousWithinAt (hv t ht)
  have ha₀ : ∀ t ∈ S, |a t| < fc.fb.A₀ := fun t ht => by
    have h : |a t| < fc.A_c := (hon t ht).2.1
    linarith only [h,fc.hA_eq,fc.fb.hA₀_pos]
  have hv₀ : ∀ t ∈ S, ‖v t‖ < fc.fb.V₀ := fun t ht => by
    have h : ‖v t‖ < fc.V_c := (hon t ht).1.2.1
    linarith only [h,fc.hV_eq,fc.fb.hV₀_pos]
  have ha' := fun t ht => (ha₀ t ht).trans_le fc.fb.hA₀_le
  have hv' := fun t ht => (hv₀ t ht).trans_le fc.fb.hV₀_le
  have hU := partial_mean_continuous hv ha g.U fun t ht =>
    contDiffAt_graphU_five fc.fb.hL gp n _ ((hv' t ht).trans_le gp.hV_le_R)
  have hA := partial_mean_continuous hv ha (speed p n g) fun t ht =>
    contDiffAt_speed_five_chart fc n (ha₀ t ht) (hv₀ t ht)
  have hz := stable_continuous fc.fb.hL gp n ha' hv'
    ((invQCLM p).continuous.comp_continuousOn hξ.neg) hU hF
  have hm := ((avgCLM.continuous.comp_continuousOn hξ).sub
    (avgCLM.continuous.comp_continuousOn (hF.clm_apply hz))).div hA
    (fun t ht => ((hon t ht).2.2.2.2.2.2 (hh t ht)).2.2.ne)
  exact (hm.smul hU).add hz

end FoldExit.Incoming
