module

public import Solution.Incoming.FrozenLimit
public import Solution.Incoming.IncomingBox

public section

/-! # The memory integral at entry in Section 4.3 -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

lemma eta_at_zero : Tendsto η (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt η 0 := Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
  have hz : η 0 = 0 := Real.zero_rpow (by norm_num)
  simpa only [hz] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

lemma lower_continuous {p : Model} {B : Box} {g : Chart} {n : ℕ} {w : X}
    (hc : chartOK p n g B) (hw : onLower p n g w) (hp : 0 < g.height w) :
    ContinuousAt g.lower w := by
  have hi := (hc.2.2.2.2.2.2 w hw.1 _ hw.2.1).1
  have hU : ContinuousAt (fun y : ℝ × X => g.U y.1 y.2) (g.low w,w) :=
    hi.2.2.2.2.1.continuousAt
  exact hU.comp (f := fun y : X => (g.low y,y))
    ((hw.2.2.2.2.2.2 hp).2.1.continuousAt.prodMk continuousAt_id)

variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {E : ℝ}
    {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}

lemma IncomingBox.finite_time (h : IncomingBox ip B m E D S J q₀) (n : ℕ)
    {x : Input} (hx : x ∈ ball p B) (T : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo 0 E ∧ T ≤ (m.run n e x).t ∧ e*T ≤ B.b/2 := by
  let C := lagConstants ip D J S.hI.le S.hY.le
  let M := max C.M (4*C.K/B.ρ)
  have ht : Tendsto (fun e : ℝ => e*T) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hlim.mul_const T
  have hm : Tendsto (fun e : ℝ => M*η e^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (eta_at_zero.pow 2).const_mul M
  filter_upwards [Ioo_mem_nhdsGT h.hE,ht.eventually (gt_mem_nhds (half_pos h.hb.1)),
    hm.eventually (gt_mem_nhds (by linarith only [h.hb.1] : 0 < B.b/4))] with e he ht' hm'
  have he' := h.entry n x hx e he
  have hsep := he'.separation C (M := M) le_rfl
  change e*T < B.b/2 at ht'
  change M*η e^2 < B.b/4 at hm'
  exact ⟨he,(mul_le_mul_iff_right₀ he.1).mp (by linarith only [hsep,he'.red.lo,ht',hm']),ht'.le⟩

lemma IncomingBox.freeze (h : IncomingBox ip B m E D S J q₀) (n : ℕ)
    {x : Input} (hx : x ∈ ball p B) :
    FreezeData ip n (proj n (down p x.1)) (proj n (down p x.2))
      (fun e => (m.run n e x).u) (fun e => (m.run n e x).v) := by
  let w := proj n (down p x.2)
  let z := contact p n m x
  have hr := (h.entry n x hx (E/2) ⟨half_pos h.hE,half_lt_self h.hE⟩).red
  have h0 : z.path 0 = w := hr.red.2.1.1
  have hw := (hr.path _ (left_mem_Icc.mpr hr.red.1.le)).1
  rw [hr.red.2.1.1] at hw
  have hR := S.hRD.trans D.hinc
  refine ⟨hw.trans_le D.hinc,?_,?_⟩
  · intro T hT
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hε' := half_pos hε
    obtain ⟨δ,hδ,hpath⟩ := Metric.continuousWithinAt_iff.mp
      (hr.red.2.1.2.1 _ (left_mem_Icc.mpr hr.red.1.le)) (ε/2) hε'
    have hV := S.hV
    have ht : Tendsto (fun e : ℝ => e*T) (𝓝[>] 0) (𝓝 0) := by
      have hlim : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hlim.mul_const T
    filter_upwards [h.finite_time n hx T,ht.eventually (gt_mem_nhds hδ),
      Ioo_mem_nhdsGT (by positivity : (0:ℝ)<ε/2/S.V)] with e he he' heV
    intro t ht'
    have hne := mul_nonneg he.1.1.le ht'.1
    have hte := mul_le_mul_of_nonneg_left ht'.2 he.1.1.le
    have hte' := hte.trans he.2.2
    have hs := ((h.entry n x hx e he.1).strip ⟨ht'.1,ht'.2.trans he.2.1⟩ hte').2.2.2
    have hz := hpath (show e*t ∈ Icc 0 z.T from ⟨hne,by linarith only [hte',hr.lo,h.hb.1]⟩)
      (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hne]; exact hte.trans_lt he')
    rw [dist_comm,dist_eq_norm]
    rw [dist_eq_norm,hr.red.2.1.1] at hz
    exact (norm_sub_le_norm_sub_add_norm_sub _ (z.path (e*t)) _).trans_lt
      ((add_lt_add (hs.trans_lt ((lt_div_iff₀' hV).mp heV.2)) hz).trans_eq (add_halves ε))
  intro T hT
  filter_upwards [h.finite_time n hx T] with e he
  have hs := h.entry n x hx e he.1
  obtain ⟨hu,hv⟩ := hs.stopped.mild he.2.1
  refine ⟨⟨he.1.1,hs.he.2.trans_le S.hsafe⟩,hu,hv.2.1,?_⟩
  intro t ht
  have ht' : t ∈ Icc 0 (m.run n e x).t := ⟨ht.1,ht.2.trans he.2.1⟩
  exact ⟨(hs.stopped.half _ ht').1.trans_le (div_le_div_of_nonneg_right hR (by norm_num)),
    (hs.stopped.small _ ht').2.trans_le hR⟩

lemma memory_integrable (ip : IncomingParams p) (n : ℕ) {z : ℝ → X} {u w : X}
    (hc : ContinuousOn z (Ici 0)) (hbd : ∀ t ≥ 0, ‖z t‖ < ip.R_inc)
    (hu : ‖u‖ < ip.R_inc) (hw : ‖w‖ < ip.R_inc) {c K : ℝ} (hc' : 0 < c)
    (h : ∀ t ≥ 0, ‖z t - u‖ ≤ Real.exp (-c*t)*K) :
    IntegrableOn (fun t => G p n 0 (z t) w - G p n 0 u w) (Ici 0) := by
  have hL := one_pos.trans_le ip.hL_G_e_ge
  have hg : ContinuousOn (fun t => G p n 0 (z t) w) (Ici (0:ℝ)) :=
    contOn_of_lip2 hL hc continuousOn_const fun r hr s hs =>
      ip.hG_lip n 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ _ _ (hbd r hr) hw (hbd s hs) hw
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-c*t)) (Ici (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc') 0).congr_set_ae Ioi_ae_eq_Ici.symm
  refine ((hi.mul_const K).const_mul ip.L_G_e).mono'
    ((hg.sub continuousOn_const).aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hb := ip.hG_lip n 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ _ _ (hbd t ht) hw hu hw
  rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (h t ht) hL.le)

theorem IncomingBox.frozen_memory (h : IncomingBox ip B m E D S J q₀) (n : ℕ)
    {x : Input} (hx : x ∈ ball p B) :
    let g := m.graph n
    let w := proj n (down p x.2)
    ∃ z, frozen p n g (down p x.1) (down p x.2) z ∧
      IntegrableOn (fun t => G p n 0 (z t) w - slow p n g w) (Ici 0) ∧
      (∀ t ≥ 0, ‖z t - g.lower w‖ ≤ Real.exp (-Real.sqrt B.b*t)*(B.ρ/4)) ∧
      ∀ T ≥ (0:ℝ), TendstoUniformlyOn (fun e => (m.run n e x).u) z (𝓝[>] 0) (Icc 0 T) := by
  intro g w
  have hf := h.freeze n hx
  obtain ⟨z,hz,hbd,hm⟩ := hf.limit
  have hr := (h.entry n x hx (E/2) ⟨half_pos h.hE,half_lt_self h.hE⟩).red
  have hmem := left_mem_Icc.mpr hr.red.1.le
  have hon := hr.red.2.2.1 _ hmem
  have hh := hr.red.2.2.2.2.1 _ (left_mem_Ico.mpr hr.red.1)
  obtain ⟨hv,hl⟩ := hr.path _ hmem
  rw [hr.red.2.1.1] at hon hh hv hl
  have hg : g = buildChart ip.rp.fc n := congrFun h.graph n
  have hc : ContinuousAt g.lower w :=
    lower_continuous (h.charts n) (by rw [hg]; exact hon) (by rw [hg]; exact hh)
  have hlow : ‖g.lower w‖ < ip.R_inc := by
    rw [hg]
    exact D.graph n (hl.trans (half_lt_self D.hR)) hv
  have hdec : ∀ t ≥ 0, ‖z t - g.lower w‖ ≤ Real.exp (-Real.sqrt B.b*t)*(B.ρ/4) := by
    intro t ht
    have hl1 := (hz t ht).tendsto_at (right_mem_Icc.mpr ht)
    have hl2 := hc.tendsto.comp ((hf.slow t ht).tendsto_at (right_mem_Icc.mpr ht))
    have hl3 : Tendsto (fun e : ℝ => Real.exp (-Real.sqrt B.b*t)*(B.ρ/4) + S.W*e)
        (𝓝[>] 0) (𝓝 (Real.exp (-Real.sqrt B.b*t)*(B.ρ/4))) := by
      have hlim : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hlim.const_mul S.W).const_add (Real.exp (-Real.sqrt B.b*t)*(B.ρ/4))
    refine le_of_tendsto_of_tendsto ((hl1.sub hl2).norm) hl3 ?_
    filter_upwards [h.finite_time n hx t] with e he
    simp only [Function.comp_apply,hg]
    exact ((h.entry n x hx e he.1).strip ⟨ht,he.2.1⟩ he.2.2).2.2.1
  have hsb := Real.sqrt_pos.mpr h.hb.1
  refine ⟨z,⟨hm,fun t ht => ip.hsafe_ball 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ (hbd t ht) hf.hw,?_⟩,
    memory_integrable ip n hm.2.1 hbd hlow hf.hw hsb hdec,hdec,hz⟩
  have hex : Tendsto (fun t : ℝ => -Real.sqrt B.b*t) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hsb)).mpr tendsto_id
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop (0:ℝ)).mono hdec) ?_
  simpa using (Real.tendsto_exp_atBot.comp hex).mul_const (B.ρ/4)

end FoldExit.Incoming
