module

public import Solution.Outgoing.TransverseSpace

public section

/-! # Continuity of the outgoing projected equation on the closed section -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {p : Model} {fc : FoldChartParams p} {n : ℕ} {z : Contact} {B : Box}
    {a b : ℝ} {u v w : X} {o : ℝ → ℝ}

open scoped ContDiff

lemma SectionPath.smooth (h : SectionPath fc n z B) :
    let g := buildChart fc n
    let I := Icc (critical g z) B.ρ
    ContinuousOn (fun a => g.U a z.v) I ∧
    ContinuousOn (fun a => transOp p fc.fb.hL fc.fb.gp n a z.v) I ∧
    ContinuousOn (fun a => fderiv ℝ (g.fluct a) z.v) I := by
  intro g I
  have hv : ContinuousOn (fun _ : ℝ => z.v) I := continuousOn_const
  have ha : ContinuousOn (fun t : ℝ => t) I := continuousOn_id
  have hU : ContinuousOn (fun t => g.U t z.v) I := fun t ht =>
    ((h.invariant t ht).2.2.2.2.1.continuousAt).comp_continuousWithinAt
      (f := fun t => (t,z.v)) ((ha.prodMk hv) t ht)
  have hd := partial_mean_continuous hv ha g.U (fun t ht => (h.invariant t ht).2.2.2.2.1)
  refine ⟨hU,continuousOn_const.sub
    ((ContinuousLinearMap.smulRightL ℝ X X avgCLM).continuous.comp_continuousOn hd),?_⟩
  let H := fun q : ℝ × X => g.fluct q.1 q.2
  let E := ContinuousLinearMap.inr ℝ ℝ X
  have hs (t : ℝ) : ContDiffAt ℝ 5 H (t,z.v) :=
    contDiffAt_graphFluct_five fc.fb.hL fc.fb.gp n t h.radius
  have hD : ContinuousOn (fun t => fderiv ℝ H (t,z.v)) I := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (f := fun t => (t,z.v))
      (g := fun q => fderiv ℝ H q)
      ((hs t).fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 5)).continuousAt
      ((ha.prodMk hv) t ht)
  refine (hD.clm_comp (continuousOn_const (c := E))).congr ?_
  intro t ht
  exact (((hs t).differentiableAt (by norm_num)).hasFDerivAt.comp
    (g := H) (f := fun u : X => (t,u)) z.v
    ((hasFDerivAt_const t _).prodMk (hasFDerivAt_id _))).fderiv

lemma SectionPath.regular (h : SectionPath fc n z B) :
    let g := buildChart fc n
    let I := Icc (critical g z) B.ρ
    ContinuousOn (sectionOp fc n z) I ∧ ContinuousOn (drift p n g z) I := by
  intro g I
  obtain ⟨hU,hT,hD⟩ := h.smooth
  have hv : ContinuousOn (fun _ : ℝ => z.v) I := continuousOn_const
  obtain ⟨hF,hFu⟩ := partial_reaction_continuous hU hv (F p n)
    (fun t ht => contDiffAt_F fc.fb.hL n (h.invariant t ht).2.2.2.1)
  have hs : ContinuousOn (fun a => source p n g a z.v) I := fun t ht =>
    (source_smooth fc.fb.hL (h.invariant t ht)).continuousAt.comp_continuousWithinAt
      (f := fun t => (t,z.v)) ((continuousOn_id.prodMk hv) t ht)
  refine ⟨hT.clm_comp hFu,?_⟩
  exact (hT.clm_apply hF).sub (hD.clm_apply
    ((continuousOn_const (c := z.V - slow p n g z.v)).add hs))

end FoldExit.Outgoing
