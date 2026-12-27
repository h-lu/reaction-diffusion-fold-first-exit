module

public import Solution.Outgoing.SectionPath

public section

/-! # Projection and mean constraints on the two outgoing sources -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {p : Model} {fc : FoldChartParams p} {n : ℕ} {z : Contact} {B : Box}
    {a b : ℝ} {u v w : X} {o : ℝ → ℝ}

lemma SectionPath.transverse (h : SectionPath fc n z B) (a : ℝ) (hu : proj n u = u) :
    let T := transOp p fc.fb.hL fc.fb.gp n a z.v
    proj n (T u) = T u ∧ avg (T u) = 0 := by
  let Y := deriv (fun b => graphU p fc.fb.hL fc.fb.gp n b z.v) a
  have hp : proj n Y = Y := proj_deriv_graphU_a fc.fb.hL fc.fb.gp n a h.radius
  have ha : avg Y = 1 := avg_deriv_graphU_a fc.fb.hL fc.fb.gp n a h.radius
  change proj n (u-avg u • Y) = u-avg u • Y ∧ avg (u-avg u • Y) = 0
  constructor
  · rw [← projCLM_eq_proj,map_sub,map_smul,projCLM_eq_proj,projCLM_eq_proj,hu,hp]
  change avg u - avg u * avg Y = 0
  rw [ha,mul_one,sub_self]

lemma SectionPath.stable_space (h : SectionPath fc n z B)
    (ha : a ∈ Icc (critical (buildChart fc n) z) B.ρ) (y : X) :
    proj n (sectionOp fc n z a y) = sectionOp fc n z a y ∧ avg (sectionOp fc n z a y) = 0 := by
  let g := buildChart fc n
  let u := fderiv ℝ (fun v => F p n 0 v z.v) (g.U a z.v) y
  refine h.transverse (u := u) a ?_
  unfold u
  rw [fderiv_F_u fc.fb.hL n (h.invariant a ha).2.2.2.1,proj_idem]

lemma SectionPath.drift_space (h : SectionPath fc n z B)
    (ha : a ∈ Icc (critical (buildChart fc n) z) B.ρ) :
    let f := drift p n (buildChart fc n) z a
    proj n f = f ∧ avg f = 0 := by
  let g := buildChart fc n
  let V := z.V - slow p n g z.v + source p n g a z.v
  let u := F₁ p n (g.U a z.v) z.v
  let T := transOp p fc.fb.hL fc.fb.gp n a z.v
  let w := fderiv ℝ (g.fluct a) z.v V
  have hu : proj n u = u := by
    unfold u F₁
    rw [deriv_F_e fc.fb.hL n (h.invariant a ha).2.2.2.1,proj_idem]
  obtain ⟨hp,hm⟩ := h.transverse a hu
  obtain ⟨hp',hm',_⟩ := fluct_derivative fc n a h.radius V
  change proj n (T u-w) = T u-w ∧ avg (T u-w) = 0
  constructor
  · rw [← projCLM_eq_proj,map_sub,projCLM_eq_proj,projCLM_eq_proj]
    exact congrArg₂ (· - ·) hp hp'
  change avg (T u) - avg w = 0
  exact (congrArg₂ (· - ·) hm hm').trans (sub_self _)

end FoldExit.Outgoing
