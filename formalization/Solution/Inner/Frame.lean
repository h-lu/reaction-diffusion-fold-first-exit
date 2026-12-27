module

public import Solution.Inner.ReactionStep
public import Solution.Inner.PassageData

@[expose] public section

/-! # Uniform neighborhoods for comparison at a frozen mean -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {fc : FoldChartParams p} {ip : IncomingParams p} {n : ℕ}
    {g : Chart} {s t e a b K Y M C d : ℝ} {u v w y V W : X} {z : Contact} {r : Run}

structure Frame (ip : IncomingParams p) (n : ℕ) (z : Contact) (b : ℝ) : Prop where
  valid : (b,z.v) ∈ domain ip.rp.fc.fb.gp
  slow : ‖z.v‖ < ip.R_inc
  fast : ‖(buildChart ip.rp.fc n).U b z.v‖ < ip.R_inc

lemma Frame.contact {D : LagBall ip} {c σ : ℝ}
    (h : ReducedWindow ip D n a c σ z w) :
    Frame ip n z (critical (buildChart ip.rp.fc n) z) :=
  ⟨domain_iff.mpr h.contact_domain,
    (h.field z.T (right_mem_Icc.mpr h.red.1.le)).small,h.contact_graph⟩

lemma Frame.interval {D : LagBall ip} {c σ ρ : ℝ}
    (h : ReducedWindow ip D n a c σ z w)
    (hρ : ρ < D.R) (hb : b ∈ Icc (critical (buildChart ip.rp.fc n) z) ρ) :
    Frame ip n z b := by
  have ht := h.path z.T (right_mem_Icc.mpr h.red.1.le)
  have h₁ : |critical (buildChart ip.rp.fc n) z| < D.R := by
    rw [← h.contact_low]
    exact ht.2.trans (half_lt_self D.hR)
  have h₂ : |b| < D.R := abs_lt.mpr ⟨(abs_lt.mp h₁).1.trans_le hb.1,hb.2.trans_lt hρ⟩
  refine ⟨domain_iff.mpr ⟨?_,h.contact_domain.2⟩,ht.1.trans_le D.hinc,D.graph n h₂ ht.1⟩
  linarith only [h₂,D.hinc,ip.hR_inc_le_A,ip.rp.hA_red_le_Ac,ip.rp.fc.hA_eq,
    ip.rp.fc.fb.hA₀_pos,ip.rp.fc.fb.hA₀_le]

lemma in_domain (ip : IncomingParams p) (ha : |a| < ip.R_inc) (hv : ‖v‖ < ip.R_inc) :
    (a,v) ∈ domain ip.rp.fc.fb.gp := by
  refine domain_iff.mpr ⟨?_,?_⟩
  · change |a| < _
    linarith only [ha,ip.hR_inc_le_A,ip.rp.hA_red_le_Ac,ip.rp.fc.hA_eq,
      ip.rp.fc.fb.hA₀_pos,ip.rp.fc.fb.hA₀_le]
  change ‖v‖ < _
  linarith only [hv,ip.hR_inc_le_V,ip.rp.hV_red_le_Vc,ip.rp.fc.hV_eq,
    ip.rp.fc.fb.hV₀_pos,ip.rp.fc.fb.hV₀_le]

structure Actual (ip : IncomingParams p) (n : ℕ) (e : ℝ) (u v V : X) (Y : ℝ) : Prop where
  param : e ∈ Ioo 0 ip.R_inc
  path : (avg u,v) ∈ domain ip.rp.fc.fb.gp
  fast : ‖u‖ < ip.R_inc
  slow : ‖v‖ < ip.R_inc
  graph : ‖(buildChart ip.rp.fc n).U (avg u) v‖ < ip.R_inc
  bound : ‖normal (buildChart ip.rp.fc n) e u v‖ ≤ Y
  laplace : lap p v (V - G p n e u v)

def baseRate (p : Model) (n : ℕ) (g : Chart) (z : Contact) (b : ℝ) :=
  z.V - slow p n g z.v + source p n g b z.v

end FoldExit.Inner
