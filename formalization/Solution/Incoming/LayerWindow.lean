module

public import Solution.Incoming.LayerScale

@[expose] public section

/-! # Uniform control of the actual fields during the initial layer -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box}
    {S : StripData ip D B.b} {J : LagRates} {q₀ δ e T : ℝ} {n : ℕ}
    {x : Input} {z : Contact} {r : Run}

structure LayerInput (A : LayerScale S J B.ρ δ) (n : ℕ) (x : Input) : Prop where
  initial : let w := proj n (down p x.2)
    let u := proj n (down p x.1)
    let g := buildChart ip.rp.fc n
    ‖u - g.lower w‖ ≤ A.r
  close : ‖proj n (down p x.2) - flat B.b‖ ≤ A.d
  center : ‖flat (center p B.b)‖ ≤ ip.R_inc/2 + A.r
  slow : NearField ip B.b δ (proj n (down p x.2))
  lower : onLower p n (buildChart ip.rp.fc n) (proj n (down p x.2))
  graph : NearField ip (FoldExit.center p B.b) δ ((buildChart ip.rp.fc n).lower (proj n (down p x.2)))

lemma Entry.layer_input (h : Entry S J q₀ n e x z r) (A : LayerScale S J B.ρ δ)
    (hh : 1 ≤ p.h) (hx : x ∈ ball p B) (hr : B.r ≤ A.d) (hδ : B.δ ≤ A.d) :
    LayerInput (B := B) A n x := by
  let w := proj n (down p x.2)
  let u := proj n (down p x.1)
  let g := buildChart ip.rp.fc n
  have ht := left_mem_Icc.mpr h.red.red.1.le
  have hon := h.red.red.2.2.1 _ ht
  have hw := (h.red.path _ ht).1
  rw [h.red.red.2.1.1] at hon hw
  have hwi : ‖w‖ < ip.R_inc := hw.trans_le D.hinc
  obtain ⟨_,_,_,hu,hv,_⟩ := box_projection hh n hx
  have hv' : ‖w - flat B.b‖ ≤ A.d + A.d * slowSize ip :=
    (hv.trans hδ).trans (le_add_of_nonneg_right (mul_nonneg A.hd.le (slowSize_pos ip).le))
  have hi := A.initial n (hu.trans hr) (hv.trans hδ) hwi hon
  have hg := A.graph n hv' hwi hon
  have hu0 : ‖u‖ < ip.R_inc/2 := by
    have h0 := (h.stopped.half 0 (left_mem_Icc.mpr h.stopped.pos.le)).1
    have hu' := (h.stopped.mild le_rfl).1.1
    rw [hu'] at h0
    exact h0.trans_le (div_le_div_of_nonneg_right (S.hRD.trans D.hinc) (by norm_num))
  have hd : A.d ≤ A.r :=
    (le_add_of_nonneg_right (mul_nonneg A.hd.le (slowSize_pos ip).le)).trans A.slow
  have hc : ‖flat (center p B.b)‖ ≤ ip.R_inc/2 + A.r := by
    have h2 := norm_sub_norm_le (flat (center p B.b)) u
    rw [norm_sub_rev] at h2
    linarith only [h2,hu0,hu,hr,hd]
  refine ⟨hi,hv.trans hδ,hc,A.localize _ _ hwi ?_,hon,A.localize _ _ ?_ ?_⟩
  · exact (hv'.trans A.slow).trans (by linarith only [A.hr])
  · have h1 := norm_sub_norm_le (g.lower w) (flat (center p B.b))
    linarith only [h1,hg,hc,A.small,ip.hR_inc_pos]
  · exact hg.trans (by linarith only [A.hr])

lemma Entry.layer_time (h : Entry S J q₀ n e x z r) (A : LayerScale S J B.ρ δ)
    (he : e < A.d) (hT : e*T ≤ A.d) : T ≤ r.t := by
  let C := lagConstants ip D J S.hI.le S.hY.le
  have h1 := h.separation C (M := trackingCut S J B.ρ) le_rfl
  have h2 := A.separate e ⟨h.he.1,he⟩
  exact (mul_le_mul_iff_right₀ h.he.1).mp
    (by linarith only [h1,h2,hT,A.time,h.red.lo,h.hb.1])

lemma Entry.layer_window (h : Entry S J q₀ n e x z r) (A : LayerScale S J B.ρ δ)
    (hi : LayerInput (B := B) A n x) (he : e < A.d) (ht : 0 < T) (hT : e*T ≤ A.d)
    (t : ℝ) (hx : t ∈ Icc 0 T) :
    let g := buildChart ip.rp.fc n
    ‖r.u t‖ < ip.R_inc/2 ∧ ‖r.u t - flat (center p B.b)‖ ≤ 3*A.r ∧
    NearField ip (center p B.b) δ (r.u t) ∧ NearField ip B.b δ (r.v t) ∧
    onLower p n g (r.v t) ∧ NearField ip (center p B.b) δ (g.lower (r.v t)) := by
  intro g
  have hle := h.layer_time A he hT
  obtain ⟨hu,hv⟩ := h.stopped.mild hle
  have hR := S.hRD.trans D.hinc
  have hbd : ∀ s ∈ Icc 0 T, ‖r.u s‖ < ip.R_inc ∧ ‖r.v s‖ < ip.R_inc := by
    intro s hs
    obtain ⟨h1,h2⟩ := h.stopped.small s ⟨hs.1,hs.2.trans hle⟩
    exact ⟨h1.trans_le hR,h2.trans_le hR⟩
  have hv' := (hbd t hx).2
  have hs := h.he.1
  have hsize : e ∈ Icc 0 ip.e_safe := ⟨hs.le,h.he.2.le.trans S.hsafe⟩
  have hvb : ‖r.v t - flat B.b‖ ≤ A.d + A.d*slowSize ip :=
    (mild_slow_flat hsize hv hbd hx).trans (add_le_add hi.close
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hx.2 hs.le).trans hT)
        (slowSize_pos ip).le))
  have h2 : e*T ≤ B.b/2 := by linarith only [hT,A.time,h.hb.1]
  obtain ⟨hon,_,hfast,_⟩ := S.strip n h.red h.he ht h2 hu hv (h.init.trans (min_le_left _ _)) t hx
  have hg := A.graph n hvb hv' hon
  have hu' : ‖r.u t‖ < ip.R_inc/2 :=
    (h.stopped.half t ⟨hx.1,hx.2.trans hle⟩).1.trans_le
      (div_le_div_of_nonneg_right hR (by norm_num))
  have hb : ‖r.u t - g.lower (r.v t)‖ ≤ A.r + A.r := by
    have h1 : Real.exp (-Real.sqrt B.b * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.sqrt_nonneg _)) hx.1)
    exact hfast.trans (add_le_add
      ((mul_le_of_le_one_left (norm_nonneg _) h1).trans hi.initial)
      ((mul_le_mul_of_nonneg_left he.le S.hW.le).trans A.width))
  have hu0 : ‖r.u t - flat (center p B.b)‖ ≤ 3*A.r :=
    (norm_sub_le_norm_sub_add_norm_sub _ (g.lower (r.v t)) _).trans
      ((add_le_add hb hg).trans_eq (by ring))
  refine ⟨hu',hu0,A.localize _ _ (hbd _ hx).1 ?_,A.localize _ _ hv' ?_,hon,A.localize _ _ ?_ ?_⟩
  · exact hu0.trans (by linarith only [A.hr])
  · exact (hvb.trans A.slow).trans (by linarith only [A.hr])
  · have h1 := norm_sub_norm_le (g.lower (r.v t)) (flat (center p B.b))
    linarith only [h1,hg,hi.center,A.small,ip.hR_inc_pos]
  · exact hg.trans (by linarith only [A.hr])

end FoldExit.Incoming
