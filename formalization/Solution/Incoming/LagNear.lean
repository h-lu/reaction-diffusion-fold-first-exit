module

public import Solution.Incoming.LagCancellation

public section

/-! # Quantitative geometry along the actual incoming trajectories -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {n : ℕ} {b e s t I Y M L : ℝ}
    {u v : ℝ → X} {z : Contact} {J : LagRates} {B : Box}

lemma LagRun.fields_end (h : LagRun ip D n b e s t I Y z u v)
    (C : LagConstants ip D J I Y) (hz : RootTube ip D n b z J)
    (ht : C.M * η e ^ 2 ≤ z.T-e*t) :
    RootField ip n (v t) ∧ ‖v t-z.path (e*t)‖ ≤ J.δ*(z.T-e*t) := by
  have hx := right_mem_Icc.mpr h.hst
  obtain ⟨hd,_,_,_,hon,_⟩ := h.tracking C hz ht t hx
  have h₀ := (overlap_scale h.he.1 C.hM ht).1
  have ha := (h.at_point hz h₀ hx hd.le).1
  have hv := (h.bounds t ⟨h.hs.le.trans h.hst,le_rfl⟩).2
  exact ⟨⟨hon,hv.trans_le D.hinc,D.graph n ha hv⟩,hd.le⟩

lemma LagRun.slow_gap (h : LagRun ip D n b e s t I Y z u v)
    (C : LagConstants ip D J I Y) (hz : RootTube ip D n b z J)
    (ht : C.M * η e ^ 2 ≤ z.T-e*t) :
    let g := buildChart ip.rp.fc n
    let d := z.T-e*t
    ‖FoldExit.slow p n g (v t) - FoldExit.slow p n g (z.path (e*t))‖ ≤
      (slowLip ip*C.P)*e*logWeight d/Real.sqrt d := by
  intro g d
  have hx := right_mem_Icc.mpr h.hst
  have hv := (h.fields_end C hz ht).1
  obtain ⟨_,hp,_,_,hon,_,hg,_⟩ := h.tracking C hz ht t hx
  obtain ⟨hθ,hd⟩ := h.window (overlap_scale h.he.1 C.hM ht).1 hx
  obtain ⟨how,hw,ha,hh⟩ := hz.path _ hθ
  have hwi := hw.trans_le D.hinc
  have h₁ : 0 < d/8 := div_pos hd.1 (by norm_num)
  have h₂ : d/8 ≤ 1 := by linarith only [hd.2]
  have h₃ : d/8 ≤ g.height (z.path (e*t)) := by linarith only [hd.1,hh]
  have hl := slow_lipschitz_away ip.rp n h₁ h₂ hon how
    (hv.small.trans_le ip.hR_inc_le_V) (hwi.trans_le ip.hR_inc_le_V)
    (((norm_Q_le _).trans_lt hv.small).trans_le ip.hR_inc_le_Z)
    (((norm_Q_le _).trans_lt hwi).trans_le ip.hR_inc_le_Z)
    (hv.mean.trans_le ip.hR_inc_le_A) (ha.trans_le (D.hinc.trans ip.hR_inc_le_A)) hg h₃
  have heq : ip.rp.C_slow_L / Real.sqrt (d/8) = slowLip ip / Real.sqrt d := by
    rw [slowLip,div_div,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/8),show 1/8*d=d/8 by ring]
  rw [heq] at hl
  refine hl.trans ((mul_le_mul_of_nonneg_left hp
    (div_nonneg (slowLip_pos ip).le (Real.sqrt_nonneg _))).trans_eq ?_)
  unfold d logWeight
  ring

lemma LagRun.slope_gap (h : LagRun ip D n b e s t I Y z u v)
    (C : LagConstants ip D J I Y) (hz : RootTube ip D n b z J)
    (ht : C.M * η e ^ 2 ≤ z.T-e*t) (A : OperatorWindow ip)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (hM : UniformPath ip b M)
    {c σ : ℝ} {w : X} (hr : ReducedWindow ip D n b c σ z w) :
    let g := buildChart ip.rp.fc n
    ‖sourceSlope p n g (g.low (v t),v t)-psi p n g z‖ ≤
      slopeFactor A * pathFactor ip (J.δ+M) * Real.sqrt (z.T-e*t) := by
  intro g
  have hx := right_mem_Icc.mpr h.hst
  obtain ⟨hθ,hd⟩ := h.window (overlap_scale h.he.1 C.hM ht).1 hx
  have hw := hr.field _ (right_mem_Icc.mpr hr.red.1.le)
  obtain ⟨hv,hnear⟩ := h.fields_end C hz ht
  have hp := ((hM.near hr).2 (e*t) (Ico_subset_Icc_self hθ)).1
  have h₁ : ‖v t-z.v‖ ≤ (J.δ+M)*(z.T-e*t) := by
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (z.path (e*t)) _).trans (add_le_add hnear hp)
  rw [← hr.contact_slope hc,mul_assoc]
  exact (hv.slope_gap hw hc A).trans (mul_le_mul_of_nonneg_left
    (hv.close hw hd (add_pos J.hδ hM.pos) h₁) (slopeFactor_pos A).le)

end FoldExit.Incoming
