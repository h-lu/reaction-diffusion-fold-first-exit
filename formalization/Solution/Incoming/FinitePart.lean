module

public import Solution.Incoming.AlongPole
public import Solution.Incoming.RegularizedVariation

public section

/-! # Finite part at reduced contact, including the frozen memory -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {n : ℕ} {B : Box}
    {b c σ : ℝ} {z : Contact} {w : X} {J : LagRates}

lemma ReducedWindow.regular_source (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (tube : RootTube ip D n b z J) (hb : 0 < b) (hT : z.T ≤ 1)
    {I : X} {P : ℝ → X}
    (hm : let g := buildChart ip.rp.fc n
      mild p n 1 0 (Ico 0 z.T) I (fun t => fderiv ℝ (slow p n g) (z.path t) (P t) +
        incomingK ip.rp.fc n (z.path t)) P) :
    let g := buildChart ip.rp.fc n
    IntegrableOn (fun t => fderiv ℝ (slow p n g) (z.path t) (P t) +
      incomingK ip.rp.fc n (z.path t) + (z.T-t)⁻¹ • contactResidue p n g z) (Ioc 0 z.T) := by
  intro g
  have hA : ContinuousOn (fun t => fderiv ℝ (slow p n g) (z.path t)) (Ico 0 z.T) := by
    intro t ht
    have hon := h.red.2.2.1 t (Ico_subset_Icc_self ht)
    have hd := slow_twice ip.rp.fc.fb.hL hc hon (h.red.2.2.2.2.1 t ht)
    exact (hd.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuousAt.comp_continuousWithinAt
      ((h.red.2.1.2.1.mono Ico_subset_Icc_self) t ht)
  have hf := (hA.clm_apply hm.2.1).add (h.source_continuous hc)
  obtain ⟨M,hM,hm'⟩ := h.compact_bounds hc
  obtain ⟨N,hN,hψ⟩ := h.slope_at_contact hc hT
  obtain ⟨u,hu,hψ'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h.red.1).mp hψ
  have hbT : b/4 < z.T := by linarith only [hb,h.lo]
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hu hbT)
  have hs0 : 0 < s := (by positivity : 0 < b/4).trans ((le_max_right _ _).trans_lt hs)
  let L := M * (lowerBoundCoeff ip + 1)
  have hL : 0 ≤ L := mul_nonneg hM (add_nonneg (pole_coefficients ip).2.2 zero_le_one)
  refine variation_regularized hm hf ⟨hs0.le,hs'⟩ ((sub_le_self _ hs0.le).trans hT)
    (poleBound_nonneg ip J hM hN) hL ?_
  intro t ht
  have ht' : t ∈ Ioo 0 z.T := ⟨hs0.trans_le ht.1,ht.2⟩
  have ht₁ : t ∈ Ico (b/4) z.T :=
    ⟨(le_max_right _ _).trans (hs.le.trans ht.1),ht.2⟩
  have ht₂ : t ∈ Icc 0 z.T := Ioo_subset_Icc_self ht'
  have hu' : t ∈ Ioo u z.T :=
    ⟨((le_max_left _ _).trans_lt hs).trans_le ht.1,ht.2⟩
  have hr1 := (sub_le_self z.T ht'.1.le).trans hT
  obtain ⟨V,hp,hl,_⟩ := h.velocity ht'
  have hk := tube.pole_bound ht₁ hr1 hp hl (hm' t ht₂) (h.invariance hc t ht₂) (hψ' hu')
  obtain ⟨hon,hv,ha,hH⟩ := tube.path t ht₁
  have hP := (hm.2.2 t (Ioo_subset_Ico_self ht')).1
  have ha' := slow_derivative_sqrt (D := D) hc hon hv ha (sub_pos.mpr ht.2) hr1
    hH hP (hm' t ht₂).joint
  rw [add_assoc,add_div,add_comm (poleBound ip J M N / Real.sqrt (z.T-t))]
  exact (norm_add_le _ _).trans (add_le_add ha' hk)

/-- The memory integral and all three existential witnesses for the
incoming finite part use the projected data of this very run family. -/
theorem IncomingBox.finite_part {m : Family} {E : ℝ} {S : StripData ip D B.b} {q₀ : ℝ}
    (h : IncomingBox ip B m E D S J q₀) (n : ℕ) {x : Input} (hx : x ∈ ball p B) :
    ∃ pStar : X, finitePart p n (m.graph n) (contact p n m x) x pStar := by
  have e := h.entry n x hx (E/2) ⟨half_pos h.hE,half_lt_self h.hE⟩
  obtain ⟨u,hf,hi,_⟩ := h.frozen_memory n hx
  have hc := h.charts n
  rw [h.graph] at hc hf hi ⊢
  let g := buildChart ip.rp.fc n
  let z := contact p n m x
  let v := proj n (down p x.2)
  let I := ∫ t in Ici (0:ℝ), G p n 0 (u t) v - slow p n g v
  have hI : proj n I = I := proj_memory hi
  obtain ⟨hk,P,hm⟩ := e.red.variation_exists hc hI
  have hreg := e.red.regular_source hc e.tube h.hb.1 e.time hm
  obtain ⟨pStar,hp⟩ := e.red.finite_limit hc hm hreg
  exact ⟨pStar,u,hf,hi,(fun t => incomingK ip.rp.fc n (z.path t)),P,hk,hm,hp⟩

end FoldExit.Incoming
