module

public import Solution.Incoming.ContactForcing
public import Solution.Outgoing.StableIntegral

@[expose] public section

/-! # Local chart data along the closed interval of outgoing means -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {p : Model} {fc : FoldChartParams p} {n : ℕ} {z : Contact} {B : Box}
    {a b : ℝ} {u v w : X} {o : ℝ → ℝ}

structure SectionPath (fc : FoldChartParams p) (n : ℕ) (z : Contact) (B : Box) : Prop where
  velocity : ‖z.v‖ < fc.fb.gp.V_g
  scalar : ∀ a ∈ Icc (critical (buildChart fc n) z) B.ρ, |a| < fc.fb.gp.A_g
  invariant : ∀ a ∈ Icc (critical (buildChart fc n) z) B.ρ,
    invariantAt p n (buildChart fc n) a z.v

lemma section_path (hc : chartOK p n (buildChart fc n) B)
    (hr : reduced p n (buildChart fc n) z w) : SectionPath fc n z B := by
  let g := buildChart fc n
  have hv := hr.2.2.1 z.T (right_mem_Icc.mpr hr.1.le)
  have he : g.low z.v = critical g z := hv.2.2.2.2.2.1 hr.2.2.2.2.2.1
  have h₁ (a : ℝ) (ha : a ∈ Icc (critical g z) B.ρ) : |a| < g.A := abs_lt.mpr
    ⟨(abs_lt.mp hv.2.1).1.trans_le (he.le.trans ha.1),
      ha.2.trans_lt ((le_max_left _ _).trans_lt hc.1)⟩
  refine ⟨?_,?_,fun a ha => (hc.2.2.2.2.2.2 z.v hv.1 a (h₁ a ha)).1⟩
  · have h₂ : ‖z.v‖ < fc.V_c := hv.1.2.1
    linarith only [h₂,fc.hV_eq,fc.fb.hV₀_pos,fc.fb.hV₀_le]
  intro a ha
  have h₂ : |a| < fc.A_c := h₁ a ha
  linarith only [h₂,fc.hA_eq,fc.fb.hA₀_pos,fc.fb.hA₀_le]

lemma SectionPath.radius (h : SectionPath fc n z B) : ‖z.v‖ < fc.fb.gp.R_g :=
  h.velocity.trans_le fc.fb.gp.hV_le_R

def sectionOp (fc : FoldChartParams p) (n : ℕ) (z : Contact) (a : ℝ) : X →L[ℝ] X :=
  (transOp p fc.fb.hL fc.fb.gp n a z.v).comp
    (fderiv ℝ (fun u => F p n 0 u z.v) ((buildChart fc n).U a z.v))

lemma sectionOp_apply (fc : FoldChartParams p) (n : ℕ) (z : Contact) (a : ℝ) (y : X) :
    sectionOp fc n z a y = stable p n (buildChart fc n) z a y := rfl

lemma SectionPath.op_bound (h : SectionPath fc n z B)
    (ha : a ∈ Icc (critical (buildChart fc n) z) B.ρ) :
    ‖sectionOp fc n z a‖ ≤ μ p 1/2 := by
  have h₁ := norm_transOp_le fc.fb.hL fc.fb.gp n a h.radius
  have h₂ := norm_fderiv_F_u_le_graph fc.fb.hL fc.fb.gp n (h.scalar a ha) h.velocity
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)).trans ?_)
  linarith only [fc.fb.gp.hDu_small,mu_nonneg p 1]

end FoldExit.Outgoing
