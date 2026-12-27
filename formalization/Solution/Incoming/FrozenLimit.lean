module

public import Solution.Incoming.MildLimit

@[expose] public section

/-! # Freezing the slow variable by a limit in physical time

The same projected fast datum is used for each parameter. In particular
the argument does not require compactness of a family of rough data.
-/

noncomputable section
open Set Filter Topology
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

variable {p : Model} {ip : IncomingParams p} {n : ℕ} {u₀ w : X}
    {u v : ℝ → ℝ → X}

structure FreezeData (ip : IncomingParams p) (n : ℕ) (u₀ w : X) (u v : ℝ → ℝ → X) : Prop where
  hw : ‖w‖ < ip.R_inc
  slow : ∀ T ≥ (0:ℝ), TendstoUniformlyOn v (fun _ => w) (𝓝[>] 0) (Icc 0 T)
  runs : ∀ T ≥ (0:ℝ), ∀ᶠ e in 𝓝[>] 0,
    e ∈ Ioo 0 ip.e_safe ∧
    mild p n 1 0 (Icc 0 T) u₀ (fun t => F p n e (u e t) (v e t)) (u e) ∧
    ContinuousOn (v e) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ‖u e t‖ < ip.R_inc/2 ∧ ‖v e t‖ < ip.R_inc

lemma FreezeData.residual (h : FreezeData ip n u₀ w u v)
    {T : ℝ} (hT : 0 ≤ T) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ e in 𝓝[>] 0, ∀ t ∈ Icc 0 T, ‖F p n e (u e t) (v e t) - F p n 0 (u e t) w‖ ≤ a := by
  have hC := ip.hC_Fe_pos
  have hL := one_pos.trans_le ip.hL_F_e_ge
  filter_upwards [h.runs T hT, Ioo_mem_nhdsGT (by positivity : (0:ℝ) < a/2/ip.C_Fe),
    Metric.tendstoUniformlyOn_iff.mp (h.slow T hT) (a/2/ip.L_F_e) (by positivity)] with e he he' hv
  intro t ht
  obtain ⟨hu,hv'⟩ := he.2.2.2 t ht
  have hu' := hu.trans (half_lt_self ip.hR_inc_pos)
  have h1 := ip.hF_e_lip n e ⟨he.1.1.le,he.1.2.le⟩ _ _ hu' hv'
  have h2 := ip.hF_lip n 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ _ _ hu' hv' hu' h.hw
  rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)] at h2
  have h3 := hv t ht
  rw [dist_comm,dist_eq_norm] at h3
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F p n 0 (u e t) (v e t)) _).trans ?_
  exact (add_le_add (h1.trans ((lt_div_iff₀' hC).mp he'.2).le)
    (h2.trans ((lt_div_iff₀' hL).mp h3).le)).trans_eq (add_halves a)

lemma FreezeData.cauchy (h : FreezeData ip n u₀ w u v) (T : ℝ) (hT : 0 ≤ T)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s ∈ 𝓝[>] (0:ℝ), ∀ a ∈ s, ∀ b ∈ s, ∀ t ∈ Icc 0 T, ‖u a t - u b t‖ ≤ ε := by
  let R := Real.exp (ip.L_F_e*T)
  let d := ε / (R*(T+1)*2)
  have hR : 0 < R := Real.exp_pos _
  have hd : 0 < d := by unfold d; positivity
  have hs := (h.runs T hT).and (h.residual hT hd)
  refine ⟨_,hs,?_⟩
  intro a ha b hb t ht
  have ha' := ha.1
  have hb' := hb.1
  have hL := one_pos.trans_le ip.hL_F_e_ge
  have h0 : R * (T*(d+d)) ≤ ε := by
    have h1 := (div_mul_cancel₀ ε (by positivity : R*(T+1)*2 ≠ 0))
    change d*(R*(T+1)*2) = ε at h1
    linarith only [h1,mul_pos hR hd]
  refine le_trans (mild_stability hT hL (add_nonneg hd.le hd.le) ha'.2.1 hb'.2.1 ?_ t ht) h0
  intro s hst
  have hu₁ := (ha'.2.2.2 s hst).1.trans (half_lt_self ip.hR_inc_pos)
  have hu₂ := (hb'.2.2.2 s hst).1.trans (half_lt_self ip.hR_inc_pos)
  have hl := ip.hF_lip n 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ _ _ hu₁ h.hw hu₂ h.hw
  rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)] at hl
  have hrev := hb.2 s hst
  rw [norm_sub_rev] at hrev
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F p n 0 (u a s) w) _).trans ?_
  rw [add_assoc,add_comm d (ip.L_F_e * _)]
  exact add_le_add (ha.2 s hst)
    ((norm_sub_le_norm_sub_add_norm_sub _ (F p n 0 (u b s) w) _).trans (add_le_add hl hrev))

theorem FreezeData.limit (h : FreezeData ip n u₀ w u v) :
    ∃ z, (∀ T ≥ (0:ℝ), TendstoUniformlyOn u z (𝓝[>] 0) (Icc 0 T)) ∧
      (∀ t ≥ 0, ‖z t‖ < ip.R_inc) ∧ mild p n 1 0 (Ici 0) u₀ (fun t => F p n 0 (z t) w) z := by
  obtain ⟨z,hz⟩ := locally_uniform_limit h.cauchy
  have hb : ∀ t ≥ 0, ‖z t‖ < ip.R_inc := by
    intro t ht
    have hmem := right_mem_Icc.mpr ht
    exact lt_of_le_of_lt (le_of_tendsto ((hz t ht).tendsto_at hmem).norm
      ((h.runs t ht).mono fun e he => (he.2.2.2 t hmem).1.le)) (half_lt_self ip.hR_inc_pos)
  have hL := one_pos.trans_le ip.hL_F_e_ge
  refine ⟨z,hz,hb,mild_uniform_limit (f := fun e t => F p n e (u e t) (v e t)) ?_ hz ?_⟩
  · intro T hT
    filter_upwards [h.runs T hT] with e he
    refine ⟨he.2.1,contOn_of_lip2 hL he.2.1.2.1 he.2.2.1 ?_⟩
    intro s hs t ht
    have hf := half_lt_self ip.hR_inc_pos
    exact ip.hF_lip n e ⟨he.1.1.le,he.1.2.le⟩ _ _ _ _
      ((he.2.2.2 s hs).1.trans hf) (he.2.2.2 s hs).2
      ((he.2.2.2 t ht).1.trans hf) (he.2.2.2 t ht).2
  intro T hT
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h.runs T hT,h.residual hT (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (hz T hT) (ε/2/ip.L_F_e) (by positivity)] with e he hr hu
  intro t ht
  rw [dist_eq_norm]
  have h1 := ip.hF_lip n 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ _ _ (hb t ht.1) h.hw
    ((he.2.2.2 t ht).1.trans (half_lt_self ip.hR_inc_pos)) h.hw
  rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)] at h1
  have h2 := hu t ht
  rw [dist_eq_norm] at h2
  have h3 := hr t ht
  rw [norm_sub_rev] at h3
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F p n 0 (u e t) w) _).trans_lt
    ((add_lt_add_of_lt_of_le (h1.trans_lt ((lt_div_iff₀' hL).mp h2)) h3).trans_eq (add_halves ε))

end FoldExit.Incoming
