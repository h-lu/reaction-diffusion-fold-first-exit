module

public import Solution.Inner.Frame
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Realization and continuity of the normal coordinate on the stopped run -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {fc : FoldChartParams p} {ip : IncomingParams p} {n : ℕ}
    {g : Chart} {s t e a b K Y M C d : ℝ} {u v w y V W : X} {z : Contact} {r : Run}

lemma Actual.invariant (h : Actual ip n e u v V Y) :
    invariantAt p n (buildChart ip.rp.fc n) (avg u) v :=
  invariantAt_of_fluct_eq ip.rp.fc.fb.hL ip.rp.fc.fb.gp n _ rfl
    (domain_iff.mp h.path).1 (domain_iff.mp h.path).2

lemma Actual.size (h : Actual ip n e u v V Y) :
    ‖u - (buildChart ip.rp.fc n).U (avg u) v‖ ≤ e*Y := by
  rw [normal_eq h.param.1,norm_smul,Real.norm_eq_abs,abs_of_pos h.param.1]
  exact mul_le_mul_of_nonneg_left h.bound h.param.1.le

lemma Actual.norm_pos (h : Actual ip n e u v V Y) : 0 ≤ Y :=
  (norm_nonneg _).trans h.bound

section
variable {D : LagBall ip} {B : Box} {S : StripData ip D B.b} {J : LagRates}
    {q₀ : ℝ} {x : Input}

lemma actual_point (h : Entry S J q₀ n e x z r) (he : e < ip.R_inc)
    (ht : t ≤ r.t) (ht' : B.b/4 ≤ e*t)
    (hl : lap p (r.v t) (V - G p n e (r.u t) (r.v t))) :
    Actual ip n e (r.u t) (r.v t) V S.Y := by
  have hj := h.join ht ht'
  have hx := right_mem_Icc.mpr hj.hst
  have ht₀ := right_mem_Icc.mpr (hj.hs.le.trans hj.hst)
  obtain ⟨hu,hv⟩ := hj.bounds _ ht₀
  have ha : |avg (r.u t)| < D.R :=
    (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) _ 0).trans_lt hu
  refine ⟨⟨h.he.1,he⟩,in_domain ip (ha.trans_le D.hinc) (hv.trans_le D.hinc),
    hu.trans_le D.hinc,hv.trans_le D.hinc,D.graph n ha hv,?_,hl⟩
  rw [normal,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.he.1),inv_mul_le_iff₀ h.he.1,
    mul_comm]
  exact hj.transv _ hx

def normalPath (g : Chart) (r : Run) (e t : ℝ) := normal g e (r.u t) (r.v t)

lemma normal_continuous (h : Entry S J q₀ n e x z r) :
    ContinuousOn (normalPath (buildChart ip.rp.fc n) r e) (Icc 0 r.t) := by
  obtain ⟨hu,hv⟩ := h.stopped.mild le_rfl
  have hx := (avgCLM.continuous.comp_continuousOn hu.2.1).prodMk hv.2.1
  have hg : ContinuousOn (fun t => (buildChart ip.rp.fc n).U (avg (r.u t)) (r.v t))
      (Icc 0 r.t) := by
    intro t ht
    have hs := h.small_fields t ht
    have ha := (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) _ 0).trans_lt hs.1
    have hd := hist_mem.mp (domain_hist (in_domain ip (a := avg (r.u t)) ha hs.2))
    exact (contDiffAt_graphU_five ip.rp.fc.fb.hL ip.rp.fc.fb.gp n (avg (r.u t)) hd).continuousAt.comp_continuousWithinAt
      (f := fun s => (avg (r.u s),r.v s)) (hx t ht)
  exact (hu.2.1.sub hg).const_smul e⁻¹

end

end FoldExit.Inner
