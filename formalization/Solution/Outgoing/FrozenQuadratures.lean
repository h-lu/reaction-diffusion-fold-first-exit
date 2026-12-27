module

public import Solution.Outgoing.QuadratureIntegral

public section

/-! # The two frozen quadratures in the prescribed mean coordinate -/

noncomputable section
open scoped ContDiff
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {p : Model} {n : ℕ} {g : Chart} {z : Contact} {B : Box} {w : X} {m : Family}
    {ip : IncomingParams p} {E c : ℝ} {x : Input}

lemma smooth_section (hL : 0 < p.L) (hc : chartOK p n g B) (hv : onLower p n g z.v)
    (hh : g.low z.v = critical g z) {a : ℝ} (ha : a ∈ Icc (critical g z) B.ρ) :
    ContDiffAt ℝ 4 (fun y => speed p n g y z.v) a ∧
    ContDiffAt ℝ 2 (fun y => source p n g y z.v) a := by
  have ht : |a| < g.A := abs_lt.mpr
    ⟨(abs_lt.mp hv.2.1).1.trans_le (hh.le.trans ha.1),
      ha.2.trans_lt ((le_max_left _ _).trans_lt hc.1)⟩
  have hi := (hc.2.2.2.2.2.2 _ hv.1 a ht).1
  have hu : ContDiffAt ℝ 4 (fun y => g.U y z.v) a :=
    (hi.2.2.2.2.1.of_le (by norm_num : (4:WithTop ℕ∞) ≤ 5)).comp
      (f := fun y => (y,z.v)) a (contDiffAt_id.prodMk contDiffAt_const)
  have hf : ContDiffAt ℝ 4 (fun y => F p n 0 (g.U y z.v) z.v) a :=
    ((contDiffAt_F hL n hi.2.2.2.1).of_le (by simp : (4:WithTop ℕ∞) ≤ ∞)).comp
      (f := fun y => ((0:ℝ),g.U y z.v,z.v)) a
      (contDiffAt_const.prodMk (hu.prodMk contDiffAt_const))
  exact ⟨avgCLM.contDiff.contDiffAt.comp a hf,
    (source_smooth hL hi).comp (f := fun y => (y,z.v)) a
      (contDiffAt_id.prodMk contDiffAt_const)⟩

theorem frozen_integrals (hL : 0 < p.L) (hc : chartOK p n g B)
    (hr : reduced p n g z w) (hs : simple p n g z B c) (hk : 0 < κ p n g z)
    (A : Airy) (pStar : X) (C : ℝ) :
    ∃ T v, quadratures p n g z B A pStar C T v := by
  obtain ⟨_,_,ha,hd,_,_,_,_,_,hp⟩ := hs
  have hv := hr.2.2.1 z.T (right_mem_Icc.mpr hr.1.le)
  have he : g.low z.v = critical g z := hv.2.2.2.2.2.1 hr.2.2.2.2.2.1
  have hz : speed p n g (critical g z) z.v = 0 := by rw [← he]; exact hv.2.2.1
  have hu := fun a (h : a ∈ Icc (critical g z) B.ρ) => smooth_section (z := z) hL hc hv he h
  have h := integrals_at_fold (f := fun a => speed p n g a z.v)
    (S := fun a => source p n g a z.v) (c := cubic p n g z)
    ha hk (fun _ h => (hu _ h).1) (fun _ h => (hu _ h).2) hz hd rfl rfl hp
  have h₁ : IntervalIntegrable (fun t => (speed p n g (critical g z+t) z.v)⁻¹ •
      (source p n g (critical g z+t) z.v-source p n g (critical g z+0) z.v) -
      (κ p n g z*t)⁻¹ • psi p n g z) volume 0 (B.ρ-critical g z) := by
    rw [add_zero]
    exact h.2
  exact ⟨_,_,h.1,h₁,rfl,rfl⟩

end FoldExit.Outgoing
