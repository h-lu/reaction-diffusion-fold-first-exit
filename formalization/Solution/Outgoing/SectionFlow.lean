module

public import Solution.Outgoing.SectionRegular
public import Solution.Outgoing.FrozenOrbit

public section

/-! # The transverse integral on the physical outgoing trajectory -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {p : Model} {fc : FoldChartParams p} {n : ℕ} {z : Contact} {B : Box}
    {a b : ℝ} {u v w : X} {o : ℝ → ℝ}

lemma SectionPath.flow (h : SectionPath fc n z B) (ho : ContinuousOn o (Iic 0))
    (hm : MapsTo o (Iic 0) (Icc (critical (buildChart fc n) z) B.ρ)) :
    StableFlow p n (fun t => sectionOp fc n z (o t)) :=
  ⟨mu_pos fc.fb.hL one_pos,h.regular.1.comp ho hm,fun _ ht y => (h.stable_space (hm ht) y).1,
    fun _ ht y => (h.stable_space (hm ht) y).2,fun _ ht => h.op_bound (hm ht)⟩

theorem fast_correction {c : ℝ} (hc : chartOK p n (buildChart fc n) B)
    (hr : reduced p n (buildChart fc n) z w)
    (hs : simple p n (buildChart fc n) z B c) (v : X) :
    ∃ u, fastCorrection p n (buildChart fc n) z B v u := by
  let g := buildChart fc n
  have h := section_path hc hr
  obtain ⟨o,hb,hl,ho⟩ := section_orbit fc.fb.hL hc hr hs
  have h₁ : ContinuousOn o (Iic 0) := fun s hs => (ho s hs).2.continuousWithinAt
  have hm : MapsTo o (Iic 0) (Icc (critical g z) B.ρ) :=
    fun _ hs => Ioc_subset_Icc_self (ho _ hs).1
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.regular.2
  have hd := fun s (hs : s ≤ 0) => h.drift_space (hm (show s ∈ Iic 0 from hs))
  obtain ⟨Y,hY,hi,_⟩ := (h.flow h₁ hm).integral (f := fun s => drift p n g z (o s))
    (C := C) (h.regular.2.comp h₁ hm) (fun _ hs => (hd _ hs).1)
    (fun _ hs => (hd _ hs).2) (fun _ hs => hC _ (hm hs))
  exact ⟨_,o,hb,hl,ho,Y,hY,hi,rfl⟩

end FoldExit.Outgoing
