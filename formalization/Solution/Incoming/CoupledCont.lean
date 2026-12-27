module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.Bridge
public import Solution.PDE.Mild
public import Solution.PDE.Uniqueness
public import Solution.Incoming.CoupledPDE
public import Solution.Incoming.CoupledFlow
import all Mathlib.Basic.Real.Basic

public section

/-! # Continuation of Coupled Mild Solutions up to Exit or `e * T = 2 * b`

Rank-uniform (`n : ℕ`, including PDE `n = 0`):
- `avg_F_flat_eq`: `avg (F p n 0 (flat a) (flat b')) = p.f (a, b', 0)`
- `coupled_mild_continue_past`: local extension past any safe interval `[0, T]`
- `exists_coupled_run_until`: maximal safe coupled mild solution up to `avg (u T_end) = ρ`
  or `e * T_end = 2 * b`, with strict separation `avg (u t) ∈ Ioo (-2 * √b) ρ` on `[0, T_end)`.
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff NNReal

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

lemma avg_F_flat_eq {p : Model} (hL : 0 < p.L) (n : ℕ) (a b' : ℝ)
    (hs : safe p 0 (flat a) (flat b')) :
    avg (F p n 0 (flat a) (flat b')) = p.f (a, b', 0) := by
  have h0 : n = 0 ∨ (0 : ℕ) < n := by
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr (Nat.pos_of_ne_zero hn)
  simp only [avg, F, proj_apply, ite_eq_left h0]
  rw [bundle_apply_of_mem hs.2.1 0]
  change Real.sqrt (q p 0) * (∫ x in -(p.L / 2)..(p.L / 2),
    p.f (value p (flat a) x, value p (flat b') x, 0) * mode p 0 x) / p.L = p.f (a, b', 0)
  simp_rw [q_zero, Real.sqrt_one, one_mul, Spectral.value_flat, mode_zero, mul_one,
    intervalIntegral.integral_const, smul_eq_mul]
  have hlen : p.L / 2 - -(p.L / 2) = p.L := by ring
  rw [hlen, mul_div_cancel_left₀ _ hL.ne']

private lemma integral_exp_neg_le {γ t : ℝ} (hγ : 0 < γ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) ≤ 1 / γ := by
  have hhd : ∀ x : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-γ * (t - s)) / γ) (Real.exp (-γ * (t - x))) x := fun x => by
    have hl : HasDerivAt (fun s : ℝ => -γ * (t - s)) γ x := by
      have := ((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul (-γ)
      exact this.congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp (-γ * (t - x))).comp x hl |>.div_const γ).congr_deriv
      (by rw [mul_div_cancel_right₀ _ hγ.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hhd x)
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
  simp only [sub_self, sub_zero, mul_zero, Real.exp_zero]
  have : 0 ≤ Real.exp (-γ * t) / γ := by positivity
  linarith

private lemma mild_congr_src {p : Model} {n : ℕ} {d s T : ℝ} {y₀ : X} {b₁ b₂ y₁ y₂ : ℝ → X}
    (hsT : s ≤ T) (hm : mild p n d s (Icc s T) y₀ b₁ y₁)
    (hy : ∀ t ∈ Icc s T, y₂ t = y₁ t) (hb : ∀ r ∈ Icc s T, b₂ r = b₁ r) :
    mild p n d s (Icc s T) y₀ b₂ y₂ := by
  refine ⟨by rw [hy s ⟨le_rfl, hsT⟩, hm.1], hm.2.1.congr hy, fun t ht => ?_⟩
  obtain ⟨hp, hi, heq⟩ := hm.2.2 t ht
  have hfeq : ∀ r ∈ Ioc s t, heat p (d * (t - r)) (b₂ r) = heat p (d * (t - r)) (b₁ r) :=
    fun r hr => congrArg (heat p (d * (t - r))) (hb r ⟨hr.1.le, hr.2.trans ht.2⟩)
  refine ⟨by rw [hy t ht]; exact hp, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hi ⊢
    exact hi.congr_fun (fun r hr => (hfeq r hr).symm) measurableSet_Ioc
  · rw [hy t ht, heq]; congr 1
    exact intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => by
      rw [uIoc_of_le ht.1] at hr; exact (hfeq r hr).symm)

/-- Extend any safe coupled mild solution on `[0, T]` strictly past `T` while staying in the
open ball `‖u‖ < ip.R_inc, ‖v‖ < ip.R_inc`. -/
theorem coupled_mild_continue_past {p : Model} (ip : IncomingParams p) (n : ℕ) {e T : ℝ}
    (he : e ∈ Icc 0 ip.e_safe) (hT : 0 ≤ T)
    {u₀ v₀ : X} {u v : ℝ → X}
    (hmu : mild p n 1 0 (Icc 0 T) u₀ (fun t => F p n e (u t) (v t)) u)
    (hmv : mild p n e 0 (Icc 0 T) v₀ (fun t => e • G p n e (u t) (v t)) v)
    (hub : ∀ t ∈ Icc 0 T, ‖u t‖ < ip.R_inc)
    (hvb : ∀ t ∈ Icc 0 T, ‖v t‖ < ip.R_inc) :
    ∃ δ > (0 : ℝ), ∃ u' v' : ℝ → X,
      (∀ t ∈ Icc 0 T, u' t = u t ∧ v' t = v t) ∧
      mild p n 1 0 (Icc 0 (T + δ)) u₀ (fun t => F p n e (u' t) (v' t)) u' ∧
      mild p n e 0 (Icc 0 (T + δ)) v₀ (fun t => e • G p n e (u' t) (v' t)) v' ∧
      (∀ t ∈ Icc 0 (T + δ), ‖u' t‖ < ip.R_inc ∧ ‖v' t‖ < ip.R_inc) := by
  set uT := u T
  set vT := v T
  have huT_lt : ‖uT‖ < ip.R_inc := hub T ⟨hT, le_rfl⟩
  have hvT_lt : ‖vT‖ < ip.R_inc := hvb T ⟨hT, le_rfl⟩
  set R := min (ip.R_inc - ‖uT‖) (ip.R_inc - ‖vT‖) / 2
  have hR_pos : 0 < R := half_pos (lt_min (sub_pos.mpr huT_lt) (sub_pos.mpr hvT_lt))
  have hball_in : ∀ q : X × X, ‖q - (uT, vT)‖ ≤ R → ‖q.1‖ < ip.R_inc ∧ ‖q.2‖ < ip.R_inc := by
    intro q hq
    rw [Prod.norm_def] at hq
    have h1 : ‖q.1 - uT‖ ≤ R := (le_max_left _ _).trans hq
    have h2 : ‖q.2 - vT‖ ≤ R := (le_max_right _ _).trans hq
    have hR1 : R ≤ (ip.R_inc - ‖uT‖) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hR2 : R ≤ (ip.R_inc - ‖vT‖) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    constructor
    · calc ‖q.1‖ = ‖uT + (q.1 - uT)‖ := by abel_nf
        _ ≤ ‖uT‖ + ‖q.1 - uT‖ := norm_add_le _ _
        _ < ip.R_inc := by linarith
    · calc ‖q.2‖ = ‖vT + (q.2 - vT)‖ := by abel_nf
        _ ≤ ‖vT‖ + ‖q.2 - vT‖ := norm_add_le _ _
        _ < ip.R_inc := by linarith
  set Lip := max ip.L_F_e (e * ip.L_G_e)
  have hLip_nn : 0 ≤ Lip := le_trans (by linarith [ip.hL_F_e_ge]) (le_max_left _ _)
  set M := max (‖F p n e uT vT‖ + ip.L_F_e * R) (e * (‖G p n e uT vT‖ + ip.L_G_e * R))
  have hM_nn : 0 ≤ M := le_trans (by have := ip.hL_F_e_ge; positivity) (le_max_left _ _)
  have hht_c1 : ContinuousWithinAt (fun t : ℝ => ‖heat p (1 * (t - T)) uT - uT‖) (Ici T) T := by
    have h0 : ContinuousOn (fun t : ℝ => heat p (1 * (t - T)) uT) (Ici T) :=
      continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
        (fun t (ht : t ∈ Ici T) => mul_nonneg zero_le_one (sub_nonneg.mpr ht)) continuousOn_const
    exact (h0.sub continuousOn_const).norm T self_mem_Ici
  have hht_c2 : ContinuousWithinAt (fun t : ℝ => ‖heat p (e * (t - T)) vT - vT‖) (Ici T) T := by
    have h0 : ContinuousOn (fun t : ℝ => heat p (e * (t - T)) vT) (Ici T) :=
      continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
        (fun t (ht : t ∈ Ici T) => mul_nonneg he.1 (sub_nonneg.mpr ht)) continuousOn_const
    exact (h0.sub continuousOn_const).norm T self_mem_Ici
  have h01 : ‖heat p (1 * (T - T)) uT - uT‖ < R / 2 := by
    simp only [sub_self, mul_zero, heat_zero, norm_zero]; exact half_pos hR_pos
  have h02 : ‖heat p (e * (T - T)) vT - vT‖ < R / 2 := by
    simp only [sub_self, mul_zero, heat_zero, norm_zero]; exact half_pos hR_pos
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.mem_nhdsWithin_iff.mp (hht_c1.eventually (gt_mem_nhds h01))
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.mem_nhdsWithin_iff.mp (hht_c2.eventually (gt_mem_nhds h02))
  set δ := min (min (δ₁ / 2) (δ₂ / 2)) (min (R / (2 * (M + 1))) (1 / (2 * (Lip + 1))))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂))
      (lt_min (div_pos hR_pos (by linarith)) (div_pos one_pos (by linarith)))
  have hδM : δ * M ≤ R / 2 := by
    have h1 : δ ≤ R / (2 * (M + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc δ * M ≤ (R / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right h1 hM_nn
      _ ≤ (R / (2 * (M + 1))) * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = R / 2 := by field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]
  have hδK : δ * Lip ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (Lip + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc δ * Lip ≤ (1 / (2 * (Lip + 1))) * Lip := mul_le_mul_of_nonneg_right h1 hLip_nn
      _ ≤ (1 / (2 * (Lip + 1))) * (Lip + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [show (Lip + 1 : ℝ) ≠ 0 by linarith]
  have hpF : ∀ q : X × X, proj n (F p n e q.1 q.2) = F p n e q.1 q.2 := fun q => proj_idem n _
  have hpG : ∀ q : X × X, proj n (e • G p n e q.1 q.2) = e • G p n e q.1 q.2 := fun q => by
    rw [← projCLM_eq_proj, map_smul, projCLM_eq_proj]
    congr 1; ext j; simp only [G, proj_apply, lp.coeFn_add, Pi.add_apply, flat_apply, Q_apply]
    by_cases h : n = 0 ∨ j < n
    · simp [h]
    · have hj0 : j ≠ 0 := by rintro rfl; exact h (Or.inr (Nat.pos_of_ne_zero fun hn => h (Or.inl hn)))
      simp [h, hj0]
  have hlipF : ∀ q₁ q₂ : X × X, ‖q₁ - (uT, vT)‖ ≤ R → ‖q₂ - (uT, vT)‖ ≤ R →
      ‖F p n e q₁.1 q₁.2 - F p n e q₂.1 q₂.2‖ ≤ Lip * ‖q₁ - q₂‖ := fun q₁ q₂ h1 h2 => by
    obtain ⟨hu1, hv1⟩ := hball_in q₁ h1
    obtain ⟨hu2, hv2⟩ := hball_in q₂ h2
    refine (ip.hF_lip n e he _ _ _ _ hu1 hv1 hu2 hv2).trans ?_
    rw [show max ‖q₁.1 - q₂.1‖ ‖q₁.2 - q₂.2‖ = ‖q₁ - q₂‖ from (Prod.norm_def (q₁ - q₂)).symm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hlipG : ∀ q₁ q₂ : X × X, ‖q₁ - (uT, vT)‖ ≤ R → ‖q₂ - (uT, vT)‖ ≤ R →
      ‖e • G p n e q₁.1 q₁.2 - e • G p n e q₂.1 q₂.2‖ ≤ Lip * ‖q₁ - q₂‖ := fun q₁ q₂ h1 h2 => by
    obtain ⟨hu1, hv1⟩ := hball_in q₁ h1
    obtain ⟨hu2, hv2⟩ := hball_in q₂ h2
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg he.1]
    refine (mul_le_mul_of_nonneg_left (ip.hG_lip n e he _ _ _ _ hu1 hv1 hu2 hv2) he.1).trans ?_
    rw [show max ‖q₁.1 - q₂.1‖ ‖q₁.2 - q₂.2‖ = ‖q₁ - q₂‖ from (Prod.norm_def (q₁ - q₂)).symm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hbdF : ∀ q : X × X, ‖q - (uT, vT)‖ ≤ R → ‖F p n e q.1 q.2‖ ≤ M := fun q hq => by
    obtain ⟨huq, hvq⟩ := hball_in q hq
    have hd := ip.hF_lip n e he q.1 q.2 uT vT huq hvq huT_lt hvT_lt
    rw [show max ‖q.1 - uT‖ ‖q.2 - vT‖ = ‖q - (uT, vT)‖ from (Prod.norm_def (q - (uT, vT))).symm] at hd
    have htri : ‖F p n e q.1 q.2‖ ≤ ‖F p n e uT vT‖ + ‖F p n e q.1 q.2 - F p n e uT vT‖ := by
      have := norm_add_le (F p n e uT vT) (F p n e q.1 q.2 - F p n e uT vT)
      rwa [add_sub_cancel] at this
    exact (htri.trans (add_le_add le_rfl (hd.trans (mul_le_mul_of_nonneg_left hq (by linarith [ip.hL_F_e_ge]))))).trans
      (le_max_left _ _)
  have hbdG : ∀ q : X × X, ‖q - (uT, vT)‖ ≤ R → ‖e • G p n e q.1 q.2‖ ≤ M := fun q hq => by
    obtain ⟨huq, hvq⟩ := hball_in q hq
    have hd := ip.hG_lip n e he q.1 q.2 uT vT huq hvq huT_lt hvT_lt
    rw [show max ‖q.1 - uT‖ ‖q.2 - vT‖ = ‖q - (uT, vT)‖ from (Prod.norm_def (q - (uT, vT))).symm] at hd
    have htri : ‖G p n e q.1 q.2‖ ≤ ‖G p n e uT vT‖ + ‖G p n e q.1 q.2 - G p n e uT vT‖ := by
      have := norm_add_le (G p n e uT vT) (G p n e q.1 q.2 - G p n e uT vT)
      rwa [add_sub_cancel] at this
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg he.1]
    exact (mul_le_mul_of_nonneg_left
      (htri.trans (add_le_add le_rfl (hd.trans (mul_le_mul_of_nonneg_left hq (by linarith [ip.hL_G_e_ge]))))) he.1).trans
      (le_max_right _ _)
  obtain ⟨u₂, v₂, hm1, hm2, hst⟩ := coupled_picard_exist (p := p) (n := n)
    (d₁ := 1) (d₂ := e) (s := T) (δ := δ) (R := R) (Lip := Lip) (M := M)
    zero_le_one he.1 hδ_pos hR_pos hLip_nn hM_nn
    (hmu.2.2 T ⟨hT, le_rfl⟩).1 (hmv.2.2 T ⟨hT, le_rfl⟩).1
    hpF hpG hlipF hlipG hbdF hbdG
    (fun t ht => by
      have hδ1 : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have h1 : ‖heat p (1 * (t - T)) uT - uT‖ < R / 2 := hb₁ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2, hδ1, hδ₁], ht.1⟩
      linarith)
    (fun t ht => by
      have hδ2 : δ ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have h2 : ‖heat p (e * (t - T)) vT - vT‖ < R / 2 := hb₂ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2, hδ2, hδ₂], ht.1⟩
      linarith)
    hδK
  let u' : ℝ → X := fun t => if t ≤ T then u t else u₂ t
  let v' : ℝ → X := fun t => if t ≤ T then v t else v₂ t
  have hagree : ∀ t ∈ Icc 0 T, u' t = u t ∧ v' t = v t := fun t ht => by
    simp [u', v', ht.2]
  have hagree2 : ∀ t ∈ Icc T (T + δ), u' t = u₂ t ∧ v' t = v₂ t := fun t ht => by
    by_cases hle : t ≤ T
    · have : t = T := le_antisymm hle ht.1; subst this
      simp [u', v', hm1.1, hm2.1]
    · simp [u', v', hle]
  have hglue1 : mild p n 1 0 (Icc 0 (T + δ)) u₀ (fun t => F p n e (u' t) (v' t)) u' := by
    have hL1 := mild_congr_src (b₂ := fun t => F p n e (u' t) (v' t)) hT hmu (fun t ht => (hagree t ht).1)
      (fun r hr => by rw [(hagree r hr).1, (hagree r hr).2])
    have hR1 := mild_congr_src (b₂ := fun t => F p n e (u' t) (v' t)) (by linarith : T ≤ T + δ)
      (show mild p n 1 T (Icc T (T + δ)) (u' T) (fun t => F p n e (u₂ t) (v₂ t)) u₂ by
        rw [(hagree T ⟨hT, le_rfl⟩).1]; exact hm1)
      (fun t ht => (hagree2 t ht).1)
      (fun r hr => by rw [(hagree2 r hr).1, (hagree2 r hr).2])
    exact mild_glue zero_le_one hT (by linarith) hL1 hR1
  have hglue2 : mild p n e 0 (Icc 0 (T + δ)) v₀ (fun t => e • G p n e (u' t) (v' t)) v' := by
    have hL2 := mild_congr_src (b₂ := fun t => e • G p n e (u' t) (v' t)) hT hmv (fun t ht => (hagree t ht).2)
      (fun r hr => by rw [(hagree r hr).1, (hagree r hr).2])
    have hR2 := mild_congr_src (b₂ := fun t => e • G p n e (u' t) (v' t)) (by linarith : T ≤ T + δ)
      (show mild p n e T (Icc T (T + δ)) (v' T) (fun t => e • G p n e (u₂ t) (v₂ t)) v₂ by
        rw [(hagree T ⟨hT, le_rfl⟩).2]; exact hm2)
      (fun t ht => (hagree2 t ht).2)
      (fun r hr => by rw [(hagree2 r hr).1, (hagree2 r hr).2])
    exact mild_glue he.1 hT (by linarith) hL2 hR2
  refine ⟨δ, hδ_pos, u', v', hagree, hglue1, hglue2, fun t ht => ?_⟩
  by_cases hle : t ≤ T
  · rw [(hagree t ⟨ht.1, hle⟩).1, (hagree t ⟨ht.1, hle⟩).2]
    exact ⟨hub t ⟨ht.1, hle⟩, hvb t ⟨ht.1, hle⟩⟩
  · have hm : t ∈ Icc T (T + δ) := ⟨le_of_not_ge hle, ht.2⟩
    rw [(hagree2 t hm).1, (hagree2 t hm).2]
    exact hball_in (u₂ t, v₂ t) (hst t hm)

private lemma coupled_unique_in_ball {p : Model} (ip : IncomingParams p) (n : ℕ) {e T : ℝ}
    (he : e ∈ Icc 0 ip.e_safe) (hT : 0 ≤ T) {u₀ v₀ : X} {u₁ v₁ u₂ v₂ : ℝ → X}
    (hu₁ : mild p n 1 0 (Icc 0 T) u₀ (fun t => F p n e (u₁ t) (v₁ t)) u₁)
    (hv₁ : mild p n e 0 (Icc 0 T) v₀ (fun t => e • G p n e (u₁ t) (v₁ t)) v₁)
    (hu₂ : mild p n 1 0 (Icc 0 T) u₀ (fun t => F p n e (u₂ t) (v₂ t)) u₂)
    (hv₂ : mild p n e 0 (Icc 0 T) v₀ (fun t => e • G p n e (u₂ t) (v₂ t)) v₂)
    (hb₁ : ∀ t ∈ Icc 0 T, ‖u₁ t‖ < ip.R_inc ∧ ‖v₁ t‖ < ip.R_inc)
    (hb₂ : ∀ t ∈ Icc 0 T, ‖u₂ t‖ < ip.R_inc ∧ ‖v₂ t‖ < ip.R_inc) :
    ∀ t ∈ Icc 0 T, u₁ t = u₂ t ∧ v₁ t = v₂ t := by
  let U : Set (X × X) := {q | ‖q.1‖ < ip.R_inc ∧ ‖q.2‖ < ip.R_inc}
  refine mild_unique_coupled (U := U) (Φ := fun q => F p n e q.1 q.2) (Ψ := fun q => e • G p n e q.1 q.2)
    zero_le_one he.1 hT ?_ hb₁ hb₂ hu₁ hv₁ hu₂ hv₂
  intro z hz
  set ρ := min (ip.R_inc - ‖z.1‖) (ip.R_inc - ‖z.2‖) / 2
  refine ⟨ρ, half_pos (lt_min (sub_pos.mpr hz.1) (sub_pos.mpr hz.2)), max ip.L_F_e (e * ip.L_G_e),
    le_trans (by linarith [ip.hL_F_e_ge]) (le_max_left _ _), fun a ha b hb => ?_⟩
  have hin : ∀ q ∈ Metric.ball z ρ, ‖q.1‖ < ip.R_inc ∧ ‖q.2‖ < ip.R_inc := fun q hq => by
    rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hq
    have h1 := (le_max_left _ _).trans_lt hq
    have h2 := (le_max_right _ _).trans_lt hq
    have hr1 : ρ ≤ (ip.R_inc - ‖z.1‖) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hr2 : ρ ≤ (ip.R_inc - ‖z.2‖) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by
        have h0 : ‖q.1‖ ≤ ‖z.1‖ + ‖q.1 - z.1‖ := by
          have := norm_add_le z.1 (q.1 - z.1); rwa [add_sub_cancel] at this
        linarith [h1, hr1, hz.1],
      by
        have h0 : ‖q.2‖ ≤ ‖z.2‖ + ‖q.2 - z.2‖ := by
          have := norm_add_le z.2 (q.2 - z.2); rwa [add_sub_cancel] at this
        linarith [h2, hr2, hz.2]⟩
  obtain ⟨ha1, ha2⟩ := hin a ha
  obtain ⟨hb1, hb2⟩ := hin b hb
  constructor
  · refine (ip.hF_lip n e he _ _ _ _ ha1 ha2 hb1 hb2).trans ?_
    rw [show max ‖a.1 - b.1‖ ‖a.2 - b.2‖ = ‖a - b‖ from (Prod.norm_def (a - b)).symm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg he.1]
    refine (mul_le_mul_of_nonneg_left (ip.hG_lip n e he _ _ _ _ ha1 ha2 hb1 hb2) he.1).trans ?_
    rw [show max ‖a.1 - b.1‖ ‖a.2 - b.2‖ = ‖a - b‖ from (Prod.norm_def (a - b)).symm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private lemma exists_tendsto_nhdsLT_of_holder {T C : ℝ} (hT : 0 < T) (hC : 0 < C) {y : ℝ → X}
    (hbd : ∀ t₁ ∈ Ico (T / 2) T, ∀ t₂ ∈ Ico (T / 2) T, t₁ ≤ t₂ →
      ‖y t₂ - y t₁‖ ≤ C * Real.sqrt (t₂ - t₁)) :
    ∃ yT : X, Tendsto y (𝓝[<] T) (𝓝 yT) := by
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩)
  set δ := min (T / 2) ((ε / C) ^ 2)
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ1 : δ ≤ T / 2 := min_le_left _ _
  have hδ2 : δ ≤ (ε / C) ^ 2 := min_le_right _ _
  refine ⟨y '' Ioo (T - δ) T, image_mem_map (Ioo_mem_nhdsLT (by linarith)), ?_⟩
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
  have hstep : ∀ {a c : ℝ}, a ∈ Ioo (T - δ) T → c ∈ Ioo (T - δ) T → a ≤ c →
      dist (y c) (y a) < ε := fun {a c} ha hc hac => by
    rw [dist_eq_norm]
    have h1 := hbd a ⟨by linarith [ha.1, hδ1], ha.2⟩ c ⟨by linarith [hc.1, hδ1], hc.2⟩ hac
    have hrt : Real.sqrt (c - a) < ε / C :=
      (Real.sqrt_lt_sqrt (sub_nonneg.mpr hac) (by linarith [ha.1, hc.2, hδ2])).trans_eq
        (Real.sqrt_sq (by positivity))
    exact h1.trans_lt ((mul_lt_mul_of_pos_left hrt hC).trans_eq (mul_div_cancel₀ _ hC.ne'))
  rcases le_total t₁ t₂ with hle | hle
  · rw [dist_comm]; exact hstep ht₁ ht₂ hle
  · exact hstep ht₂ ht₁ hle

private lemma continuousOn_extend_right_Ico {T : ℝ} {y : ℝ → X} {yT : X}
    (hyc : ContinuousOn y (Ico 0 T)) (hyt : Tendsto y (𝓝[<] T) (𝓝 yT)) :
    ContinuousOn (fun t => if t < T then y t else yT) (Icc 0 T) := fun t ht => by
  by_cases htT : t < T
  · have hmem : Ico 0 T ∈ 𝓝[Icc 0 T] t := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htT), self_mem_nhdsWithin] with r hr1 hr2
      exact ⟨hr2.1, hr1⟩
    exact ((hyc t ⟨ht.1, htT⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      (by filter_upwards [hmem] with r hr; simp [hr.2]) (by simp [htT])
  · have htT_eq : t = T := le_antisymm ht.2 (le_of_not_gt htT)
    rw [htT_eq, ContinuousWithinAt, show (if T < T then y T else yT) = yT by simp,
      Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hyt ε hε
    refine ⟨δ, hδ, fun r hr hd => ?_⟩
    by_cases hrT : r < T
    · simp only [ite_eq_left hrT]; exact hb hrT hd
    · have hrT_eq : r = T := le_antisymm hr.2 (le_of_not_gt hrT)
      rw [hrT_eq]; simp [hε]

private lemma mild_extend_right_Ico {p : Model} {n : ℕ} {d T : ℝ} (hd : 0 ≤ d) (hT : 0 < T)
    {y₀ : X} {b y : ℝ → X} (hm : mild p n d 0 (Ico 0 T) y₀ b y)
    (hyc : ContinuousOn y (Icc 0 T)) (hbc : ContinuousOn b (Icc 0 T)) :
    mild p n d 0 (Icc 0 T) y₀ b y := by
  refine ⟨hm.1, hyc, fun t ht => ?_⟩
  by_cases htT : t < T
  · exact hm.2.2 t ⟨ht.1, htT⟩
  · have htT_eq : t = T := le_antisymm ht.2 (le_of_not_gt htT)
    rw [htT_eq]
    have hIcc_mem : Icc 0 T ∈ 𝓝[<] T := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hT), self_mem_nhdsWithin] with q h1 h2
      exact ⟨h1.le, h2.le⟩
    have hL_t : Tendsto y (𝓝[<] T) (𝓝 (y T)) :=
      (hyc T ⟨hT.le, le_rfl⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hIcc_mem))
    have hpr : proj n (y T) = y T := by
      have ht1 : Tendsto (fun q => projCLM n (y q)) (𝓝[<] T) (𝓝 (projCLM n (y T))) :=
        ((projCLM n).continuous.tendsto (y T)).comp hL_t
      have hproj_eq : projCLM n (y T) = y T := tendsto_nhds_unique (ht1.congr' (by
        filter_upwards [Ioo_mem_nhdsLT hT] with q hq
        rw [projCLM_eq_proj]; exact (hm.2.2 q ⟨hq.1.le, hq.2⟩).1)) hL_t
      rwa [projCLM_eq_proj] at hproj_eq
    have hduh_c : ContinuousOn (fun q => ∫ r in (0 : ℝ)..q, heat p (d * (q - r)) (b r)) (Icc 0 T) :=
      continuousOn_duhamel p hd hT.le hbc
    have hht_c : ContinuousOn (fun q => heat p (d * (q - 0)) y₀) (Icc 0 T) :=
      continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
        (fun q (hq : q ∈ Icc 0 T) => mul_nonneg hd (by linarith [hq.1])) continuousOn_const
    have hR_t : Tendsto (fun q => heat p (d * (q - 0)) y₀ + ∫ r in (0 : ℝ)..q, heat p (d * (q - r)) (b r))
        (𝓝[<] T) (𝓝 (heat p (d * (T - 0)) y₀ + ∫ r in (0 : ℝ)..T, heat p (d * (T - r)) (b r))) :=
      ((hht_c.add hduh_c) T ⟨hT.le, le_rfl⟩).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hIcc_mem))
    have hi : IntervalIntegrable (fun r => heat p (d * (T - r)) (b r)) volume 0 T :=
      (continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun r (hr : r ∈ Icc 0 T) => mul_nonneg hd (sub_nonneg.mpr hr.2)) hbc).intervalIntegrable_of_Icc hT.le
    exact ⟨hpr, hi, tendsto_nhds_unique hL_t (hR_t.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hT] with q hq
      exact (hm.2.2 q ⟨hq.1.le, hq.2⟩).2.2.symm))⟩

private lemma good_u_gt_left {p : Model} (ip : IncomingParams p) (n : ℕ) {b ρ e S : ℝ}
    (hb : 0 < b) (hρ : 0 < ρ) (hb_max : b < ip.rp.b_max)
    (he : e ∈ Ioo 0 ip.e_safe)
    (hlevel : 2 * Real.sqrt b + ρ < ip.R_inc / 4)
    (hf_left : ∀ b' ∈ Icc (-b) b, 2 * b ≤ p.f (-(2 * Real.sqrt b), b', 0))
    (hCFe_small : ip.C_Fe * e < b / 4)
    {u₀ v₀ : X} (havg_v₀ : avg v₀ = b)
    {B_u B_v : ℝ}
    (hBu_r : B_u < b / (4 * ip.L_F_e)) (hBv_r : B_v < b / (4 * ip.L_F_e))
    {u v : ℝ → X}
    (hS : 0 < S) (hSle : S ≤ 2 * b / e)
    (hmu : mild p n 1 0 (Icc 0 S) u₀ (fun t => F p n e (u t) (v t)) u)
    (hmv : mild p n e 0 (Icc 0 S) v₀ (fun t => e • G p n e (u t) (v t)) v)
    (hbd : ∀ t ∈ Icc 0 S, ‖u t‖ < ip.R_inc ∧ ‖v t‖ < ip.R_inc)
    (hau : ∀ t ∈ Ico 0 S, avg (u t) ∈ Ioo (-(2 * Real.sqrt b)) ρ)
    (hQ : ∀ t ∈ Icc 0 S, ‖Q (u t)‖ ≤ B_u ∧ ‖Q (v t)‖ ≤ B_v) :
    ∀ t ∈ Icc 0 S, -(2 * Real.sqrt b) < avg (u t) := by
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  have he_m : e ∈ Icc 0 ip.e_safe := ⟨he.1.le, he.2.le⟩
  intro t ht
  by_cases htS : t < S
  · exact (hau t ⟨ht.1, htS⟩).1
  · have htS_eq : t = S := le_antisymm ht.2 (le_of_not_gt htS)
    rw [htS_eq]
    by_contra hle; push Not at hle
    have heq_a : avg (u S) = -(2 * Real.sqrt b) := by
      have hge : -(2 * Real.sqrt b) ≤ avg (u S) := by
        have ht1 : Tendsto (fun r => avgCLM (u r)) (𝓝[<] S) (𝓝 (avg (u S))) := by
          have hmem : Icc 0 S ∈ 𝓝[<] S := by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hS), self_mem_nhdsWithin] with q hq1 hq2
            exact ⟨hq1.le, hq2.le⟩
          exact avgCLM.continuous.continuousAt.tendsto.comp
            ((hmu.2.1 S ⟨hS.le, le_rfl⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem)))
        exact ge_of_tendsto ht1 (by filter_upwards [Ioo_mem_nhdsLT hS] with r hr; exact (hau r ⟨hr.1.le, hr.2⟩).1.le)
      linarith
    have hderiv_l : HasDerivWithinAt (fun r => avg (u r)) (avg (F p n e (u S) (v S))) (Icc 0 S) S := by
      have hFe_c : ContinuousOn (fun r => avg (F p n e (u r) (v r))) (Icc 0 S) := fun r hr => by
        rw [Metric.continuousWithinAt_iff]; intro ε hε
        have hK : 0 < ip.L_F_e := by linarith [ip.hL_F_e_ge]
        obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hmu.2.1 r hr) (ε / ip.L_F_e) (div_pos hε hK)
        obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hmv.2.1 r hr) (ε / ip.L_F_e) (div_pos hε hK)
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hd => ?_⟩
        rw [Real.dist_eq]
        have h0 : |avg (F p n e (u q) (v q)) - avg (F p n e (u r) (v r))| ≤
            ‖F p n e (u q) (v q) - F p n e (u r) (v r)‖ :=
          lp.norm_apply_le_norm (by simp) _ 0
        refine (h0.trans (ip.hF_lip n e he_m _ _ _ _ (hbd q hq).1 (hbd q hq).2 (hbd r hr).1 (hbd r hr).2)).trans_lt ?_
        have hd1 := hb₁ hq (lt_of_lt_of_le hd (min_le_left _ _))
        have hd2 := hb₂ hq (lt_of_lt_of_le hd (min_le_right _ _))
        rw [dist_eq_norm] at hd1 hd2
        exact (mul_lt_mul_of_pos_left (max_lt hd1 hd2) hK).trans_eq (mul_div_cancel₀ _ hK.ne')
      have hprim : HasDerivWithinAt (fun r => avg u₀ + ∫ s in (0 : ℝ)..r, avg (F p n e (u s) (v s)))
          (avg (F p n e (u S) (v S))) (Icc 0 S) S :=
        (hasDerivWithinAt_integral_Icc hS.le hFe_c ⟨hS.le, le_rfl⟩).const_add (avg u₀)
      exact hprim.congr (fun r hr => avg_mild (I := Icc 0 S) zero_le_one hr.1 hr hmu)
        (avg_mild (I := Icc 0 S) zero_le_one hS.le ⟨hS.le, le_rfl⟩ hmu)
    have hslope_le : avg (F p n e (u S) (v S)) ≤ 0 := by
      have hmem_l : Icc 0 S \ {S} ∈ 𝓝[<] S := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hS), self_mem_nhdsWithin] with q hq1 hq2
        exact ⟨⟨hq1.le, hq2.le⟩, ne_of_lt hq2⟩
      have h1 : Tendsto (slope (fun r => avg (u r)) S) (𝓝[<] S) (𝓝 (avg (F p n e (u S) (v S)))) :=
        (hasDerivWithinAt_iff_tendsto_slope.mp hderiv_l).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem_l))
      refine le_of_tendsto h1 ?_
      filter_upwards [Ioo_mem_nhdsLT hS] with r hr
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos
        (by linarith [(hau r ⟨hr.1.le, hr.2⟩).1, heq_a])
        (by linarith [hr.2])
    obtain ⟨hQu, hQv⟩ := hQ S ⟨hS.le, le_rfl⟩
    have hav_eq : avg (v S) = b - e * S := by
      simpa [havg_v₀] using avg_v_eq (p := p) (n := n) (e := e) (T := S) he.1.le hmv ⟨hS.le, le_rfl⟩
    have hav_mem : avg (v S) ∈ Icc (-b) b := by
      rw [hav_eq]; exact ⟨by have := (le_div_iff₀' he.1).mp hSle; linarith, by nlinarith [he.1, hS.le]⟩
    have hfl_u_lt : ‖flat (-(2 * Real.sqrt b))‖ < ip.R_inc := by
      rw [Spectral.norm_flat, abs_neg, abs_of_pos (by positivity)]
      linarith [hρ, hlevel, ip.hR_inc_pos]
    have hfl_v_lt : ‖flat (avg (v S))‖ < ip.R_inc := by
      rw [Spectral.norm_flat]
      have h1 : b < 1 := lt_of_lt_of_le hb_max ip.rp.hb_max_one
      have hb2 : b < 2 * Real.sqrt b := by
        have hs : Real.sqrt b < 1 := (Real.sqrt_lt_sqrt hb.le h1).trans_eq Real.sqrt_one
        have : Real.sqrt b * Real.sqrt b < 2 * Real.sqrt b := by nlinarith [Real.sqrt_pos.mpr hb]
        rwa [Real.mul_self_sqrt hb.le] at this
      have := abs_le.mpr hav_mem; linarith [hρ, hlevel]
    have h0e : (0 : ℝ) ∈ Icc 0 ip.e_safe := ⟨le_rfl, ip.he_safe_pos.le⟩
    have hf0 := avg_F_flat_eq hL n (-(2 * Real.sqrt b)) (avg (v S))
      (ip.hsafe_ball 0 h0e _ _ hfl_u_lt hfl_v_lt)
    have he_err : |avg (F p n e (u S) (v S)) - avg (F p n 0 (u S) (v S))| ≤ ip.C_Fe * e :=
      (lp.norm_apply_le_norm (by simp) _ 0).trans
        (ip.hF_e_lip n e he_m _ _ (hbd S ⟨hS.le, le_rfl⟩).1 (hbd S ⟨hS.le, le_rfl⟩).2)
    have hq_err : |avg (F p n 0 (u S) (v S)) - avg (F p n 0 (flat (-(2 * Real.sqrt b))) (flat (avg (v S))))| ≤
        ip.L_F_e * max ‖Q (u S)‖ ‖Q (v S)‖ := by
      refine (lp.norm_apply_le_norm (by simp) _ 0).trans
        ((ip.hF_lip n 0 h0e _ _ _ _ (hbd S ⟨hS.le, le_rfl⟩).1 (hbd S ⟨hS.le, le_rfl⟩).2
          hfl_u_lt hfl_v_lt).trans_eq ?_)
      have h1 : u S - flat (-(2 * Real.sqrt b)) = Q (u S) := by rw [← heq_a]; rfl
      have h2 : v S - flat (avg (v S)) = Q (v S) := rfl
      rw [h1, h2]
    have hq_small : ip.L_F_e * max ‖Q (u S)‖ ‖Q (v S)‖ < b / 4 := by
      have hLF : 0 < ip.L_F_e := by linarith [ip.hL_F_e_ge]
      have hm : max ‖Q (u S)‖ ‖Q (v S)‖ < b / (4 * ip.L_F_e) :=
        max_lt (lt_of_le_of_lt hQu hBu_r) (lt_of_le_of_lt hQv hBv_r)
      calc ip.L_F_e * max ‖Q (u S)‖ ‖Q (v S)‖ < ip.L_F_e * (b / (4 * ip.L_F_e)) :=
            mul_lt_mul_of_pos_left hm hLF
        _ = b / 4 := by field_simp [hLF.ne']
    have hfl_ge := hf_left (avg (v S)) hav_mem
    linarith [(abs_le.mp he_err).1, (abs_le.mp hq_err).1]

/-- Maximal safe coupled mild solution up to `avg (u T_end) = ρ` or `e * T_end = 2 * b`. -/
theorem exists_coupled_run_until {p : Model} (ip : IncomingParams p) (n : ℕ) {b ρ e : ℝ}
    (hb : 0 < b) (hρ : 0 < ρ) (hb_max : b < ip.rp.b_max)
    (he : e ∈ Ioo 0 ip.e_safe)
    (hlevel : 2 * Real.sqrt b + ρ < ip.R_inc / 4)
    (hf_left : ∀ b' ∈ Icc (-b) b, 2 * b ≤ p.f (-(2 * Real.sqrt b), b', 0))
    (hCFe_small : ip.C_Fe * e < b / 4)
    {u₀ v₀ : X}
    (hu₀_p : proj n u₀ = u₀) (hv₀_p : proj n v₀ = v₀)
    (havg_v₀ : avg v₀ = b)
    (havg_u₀ : avg u₀ ∈ Ioo (-(2 * Real.sqrt b)) ρ)
    (hfluct_small :
      let γ := μ p 1 / 2
      let K_v := ip.L_G_e + ip.L_G_e * ip.L_F_e / γ
      let B_v := Real.exp (K_v * (2 * ip.rp.b_max)) * (‖Q v₀‖ + (ip.L_G_e / γ) * e * ‖Q u₀‖)
      let B_u := ‖Q u₀‖ + (ip.L_F_e / γ) * B_v
      B_u < min (ip.R_inc / 4) (b / (4 * ip.L_F_e)) ∧
      B_v < min (ip.R_inc / 4) (b / (4 * ip.L_F_e))) :
    ∃ T_end ∈ Ioc 0 (2 * b / e), ∃ T_ext > T_end, ∃ u v : ℝ → X,
      mild p n 1 0 (Icc 0 T_ext) u₀ (fun t => F p n e (u t) (v t)) u ∧
      mild p n e 0 (Icc 0 T_ext) v₀ (fun t => e • G p n e (u t) (v t)) v ∧
      (∀ t ∈ Icc 0 T_ext, ‖u t‖ < ip.R_inc ∧ ‖v t‖ < ip.R_inc ∧ safe p e (u t) (v t)) ∧
      (∀ t ∈ Ico 0 T_end, avg (u t) ∈ Ioo (-(2 * Real.sqrt b)) ρ) ∧
      (avg (u T_end) = ρ ∨ (e * T_end = 2 * b ∧ avg (u T_end) ≤ ρ)) := by
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have he_m : e ∈ Icc 0 ip.e_safe := ⟨he.1.le, he.2.le⟩
  set γ := μ p 1 / 2
  have hγ : 0 < γ := by positivity
  set K_v := ip.L_G_e + ip.L_G_e * ip.L_F_e / γ
  set B_v := Real.exp (K_v * (2 * ip.rp.b_max)) * (‖Q v₀‖ + (ip.L_G_e / γ) * e * ‖Q u₀‖)
  set B_u := ‖Q u₀‖ + (ip.L_F_e / γ) * B_v
  obtain ⟨hBu_lt, hBv_lt⟩ := hfluct_small
  have hQ_bound : ∀ {S : ℝ} {u v : ℝ → X}, 0 ≤ S → S ≤ 2 * b / e →
      mild p n 1 0 (Icc 0 S) u₀ (fun t => F p n e (u t) (v t)) u →
      mild p n e 0 (Icc 0 S) v₀ (fun t => e • G p n e (u t) (v t)) v →
      (∀ t ∈ Icc 0 S, ‖u t‖ < ip.R_inc ∧ ‖v t‖ < ip.R_inc) →
      ∀ t ∈ Icc 0 S, ‖Q (u t)‖ ≤ B_u ∧ ‖Q (v t)‖ ≤ B_v := fun {S u v} hS hSle hmu hmv hbd t ht => by
    have hSe : e * S ≤ 2 * ip.rp.b_max := by
      have : e * S ≤ 2 * b := (le_div_iff₀' he.1).mp hSle
      linarith
    have hfl_all := fluct_bounds ip n he_m hS hSe hmu hmv (fun r hr => (hbd r hr).1) (fun r hr => (hbd r hr).2)
    obtain ⟨hQu, hQv⟩ := hfl_all t ht
    have hconv : ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * ‖Q (v s)‖ ≤ B_v / γ := by
      have hQv_c : ContinuousOn (fun s => ‖Q (v s)‖) (Icc 0 t) :=
        ((QCLM.continuous.comp_continuousOn (hmv.2.1.mono (Icc_subset_Icc_right ht.2))).norm).congr fun s _ => by simp [QCLM_eq_Q]
      have hi1 : IntervalIntegrable (fun s => Real.exp (-γ * (t - s)) * ‖Q (v s)‖) volume 0 t :=
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul hQv_c).intervalIntegrable_of_Icc ht.1
      have hi2 : IntervalIntegrable (fun s => Real.exp (-γ * (t - s)) * B_v) volume 0 t :=
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc ht.1
      refine (intervalIntegral.integral_mono_on ht.1 hi1 hi2 fun s hs =>
        mul_le_mul_of_nonneg_left (hfl_all s ⟨hs.1, hs.2.trans ht.2⟩).2 (Real.exp_pos _).le).trans ?_
      rw [intervalIntegral.integral_mul_const]
      have hE : ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) ≤ 1 / γ := integral_exp_neg_le hγ
      have hBv_nn : 0 ≤ B_v := by
        dsimp only [B_v]
        have := ip.hL_G_e_ge; have := he.1; positivity
      exact (mul_le_mul_of_nonneg_right hE hBv_nn).trans_eq (by ring)
    have hQu_le : ‖Q (u t)‖ ≤ B_u := by
      have he1 : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have hL1 := mul_le_mul_of_nonneg_right he1 (norm_nonneg (Q u₀))
      have hL2 := mul_le_mul_of_nonneg_left hconv (by linarith [ip.hL_F_e_ge] : 0 ≤ ip.L_F_e)
      have hmul : ip.L_F_e * (B_v / γ) = ip.L_F_e / γ * B_v := by ring
      dsimp only [B_u]; linarith
    exact ⟨hQu_le, hQv⟩
  have hnorm_from_Q : ∀ {S : ℝ} {u v : ℝ → X}, 0 ≤ S → S ≤ 2 * b / e →
      mild p n 1 0 (Icc 0 S) u₀ (fun t => F p n e (u t) (v t)) u →
      mild p n e 0 (Icc 0 S) v₀ (fun t => e • G p n e (u t) (v t)) v →
      (∀ t ∈ Icc 0 S, ‖u t‖ < ip.R_inc ∧ ‖v t‖ < ip.R_inc) →
      (∀ t ∈ Icc 0 S, avg (u t) ∈ Icc (-(2 * Real.sqrt b)) ρ) →
      ∀ t ∈ Icc 0 S, ‖u t‖ < ip.R_inc / 2 ∧ ‖v t‖ < ip.R_inc / 2 :=
    fun {S u v} hS hSle hmu hmv hbd hau t ht => by
      obtain ⟨hQu, hQv⟩ := hQ_bound hS hSle hmu hmv hbd t ht
      have hau_abs : |avg (u t)| ≤ 2 * Real.sqrt b + ρ := abs_le.mpr
        ⟨by linarith [(hau t ht).1, hρ], by linarith [(hau t ht).2, Real.sqrt_nonneg b]⟩
      have hav_eq : avg (v t) = b - e * t := by
        simpa [havg_v₀] using avg_v_eq (p := p) (n := n) (e := e) (T := S) he.1.le hmv ht
      have hav_abs : |avg (v t)| ≤ b := by
        rw [hav_eq]
        exact abs_le.mpr ⟨by have : e * t ≤ 2 * b := (le_div_iff₀' he.1).mp (ht.2.trans hSle); linarith,
          by nlinarith [he.1, ht.1]⟩
      have hb_lt : b < 2 * Real.sqrt b := by
        have h1 : b < 1 := lt_of_lt_of_le hb_max ip.rp.hb_max_one
        have : Real.sqrt b * Real.sqrt b < 2 * Real.sqrt b := by
          have hs : Real.sqrt b < 1 := (Real.sqrt_lt_sqrt hb.le h1).trans_eq Real.sqrt_one
          nlinarith [Real.sqrt_pos.mpr hb]
        rwa [Real.mul_self_sqrt hb.le] at this
      have hnu : ‖u t‖ ≤ |avg (u t)| + ‖Q (u t)‖ := by
        calc ‖u t‖ = ‖flat (avg (u t)) + Q (u t)‖ := congrArg (‖·‖) (by simp [Q])
          _ ≤ ‖flat (avg (u t))‖ + ‖Q (u t)‖ := norm_add_le _ _
          _ = |avg (u t)| + ‖Q (u t)‖ := by rw [Spectral.norm_flat]
      have hnv : ‖v t‖ ≤ |avg (v t)| + ‖Q (v t)‖ := by
        calc ‖v t‖ = ‖flat (avg (v t)) + Q (v t)‖ := congrArg (‖·‖) (by simp [Q])
          _ ≤ ‖flat (avg (v t))‖ + ‖Q (v t)‖ := norm_add_le _ _
          _ = |avg (v t)| + ‖Q (v t)‖ := by rw [Spectral.norm_flat]
      exact ⟨by linarith [hBu_lt.trans_le (min_le_left _ _)],
             by linarith [hBv_lt.trans_le (min_le_left _ _)]⟩
  let Good : ℝ → (ℝ → X) → (ℝ → X) → Prop := fun S u v =>
    0 < S ∧ S ≤ 2 * b / e ∧
    mild p n 1 0 (Icc 0 S) u₀ (fun t => F p n e (u t) (v t)) u ∧
    mild p n e 0 (Icc 0 S) v₀ (fun t => e • G p n e (u t) (v t)) v ∧
    (∀ t ∈ Icc 0 S, ‖u t‖ < ip.R_inc ∧ ‖v t‖ < ip.R_inc) ∧
    (∀ t ∈ Ico 0 S, avg (u t) ∈ Ioo (-(2 * Real.sqrt b)) ρ)
  have hGood_u_ge : ∀ {S : ℝ} {u v : ℝ → X}, Good S u v → ∀ t ∈ Icc 0 S, -(2 * Real.sqrt b) < avg (u t) :=
    fun {_ _ _} hg => good_u_gt_left ip n hb hρ hb_max he hlevel hf_left hCFe_small havg_v₀
      (hBu_lt.trans_le (min_le_right _ _)) (hBv_lt.trans_le (min_le_right _ _))
      hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2
      (hQ_bound hg.1.le hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1)
  have hu₀_lt : ‖u₀‖ < ip.R_inc := by
    have hQu0 : ‖Q u₀‖ ≤ B_u := by
      have : 0 ≤ (ip.L_F_e / γ) * B_v := by
        have := ip.hL_F_e_ge; have := ip.hL_G_e_ge; have := he.1; dsimp only [B_v]; positivity
      dsimp only [B_u]; linarith
    have ha0 : |avg u₀| ≤ 2 * Real.sqrt b + ρ := abs_le.mpr
      ⟨by linarith [havg_u₀.1, hρ], by linarith [havg_u₀.2, Real.sqrt_nonneg b]⟩
    calc ‖u₀‖ = ‖flat (avg u₀) + Q u₀‖ := congrArg (‖·‖) (by simp [Q])
      _ ≤ ‖flat (avg u₀)‖ + ‖Q u₀‖ := norm_add_le _ _
      _ = |avg u₀| + ‖Q u₀‖ := by rw [Spectral.norm_flat]
      _ < ip.R_inc := by linarith [hBu_lt.trans_le (min_le_left _ _), ip.hR_inc_pos]
  have hv₀_lt : ‖v₀‖ < ip.R_inc := by
    have hQv0 : ‖Q v₀‖ ≤ B_v := by
      have he1 : 1 ≤ Real.exp (K_v * (2 * ip.rp.b_max)) :=
        Real.one_le_exp (by have := ip.hL_G_e_ge; have := ip.hL_F_e_ge; have := ip.rp.hb_max_pos; positivity)
      have h0 : 0 ≤ (ip.L_G_e / γ) * e * ‖Q u₀‖ := by have := ip.hL_G_e_ge; have := he.1; positivity
      dsimp only [B_v]; nlinarith [norm_nonneg (Q v₀)]
    have hb2 : b < 2 * Real.sqrt b := by
      have h1 : b < 1 := lt_of_lt_of_le hb_max ip.rp.hb_max_one
      have hs : Real.sqrt b < 1 := (Real.sqrt_lt_sqrt hb.le h1).trans_eq Real.sqrt_one
      have : Real.sqrt b * Real.sqrt b < 2 * Real.sqrt b := by nlinarith [Real.sqrt_pos.mpr hb]
      rwa [Real.mul_self_sqrt hb.le] at this
    calc ‖v₀‖ = ‖flat (avg v₀) + Q v₀‖ := congrArg (‖·‖) (by simp [Q])
      _ ≤ ‖flat (avg v₀)‖ + ‖Q v₀‖ := norm_add_le _ _
      _ = |avg v₀| + ‖Q v₀‖ := by rw [Spectral.norm_flat]
      _ < ip.R_inc := by rw [havg_v₀, abs_of_pos hb]; linarith [hBv_lt.trans_le (min_le_left _ _), ip.hR_inc_pos]
  let Ω : Set ℝ := {S | ∃ u v, Good S u v}
  have hΩ_ne : Ω.Nonempty := by
    have h0m : mild p n 1 0 (Icc 0 0) u₀ (fun _ => F p n e u₀ v₀) (fun _ => u₀) :=
      ⟨rfl, continuousOn_const, fun t ht => by
        have : t = 0 := le_antisymm ht.2 ht.1; subst this
        exact ⟨hu₀_p, by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le_rfl]; simp, by simp [heat_zero]⟩⟩
    have h0v : mild p n e 0 (Icc 0 0) v₀ (fun _ => e • G p n e u₀ v₀) (fun _ => v₀) :=
      ⟨rfl, continuousOn_const, fun t ht => by
        have : t = 0 := le_antisymm ht.2 ht.1; subst this
        exact ⟨hv₀_p, by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le_rfl]; simp, by simp [heat_zero]⟩⟩
    obtain ⟨δ, hδ, u', v', hagree, hm1, hm2, hbd⟩ := coupled_mild_continue_past ip n he_m le_rfl h0m h0v
      (fun _ _ => hu₀_lt) (fun _ _ => hv₀_lt)
    have ha_c : ContinuousOn (fun t => avg (u' t)) (Icc 0 δ) :=
      avgCLM.continuous.comp_continuousOn (by simpa only [zero_add] using hm1.2.1)
    have h0a : avg (u' 0) ∈ Ioo (-(2 * Real.sqrt b)) ρ := by rwa [(hagree 0 ⟨le_rfl, le_rfl⟩).1]
    obtain ⟨η, hη, hηb⟩ := Metric.mem_nhdsWithin_iff.mp
      (ha_c.continuousWithinAt ⟨le_rfl, hδ.le⟩ |>.eventually (isOpen_Ioo.mem_nhds h0a))
    set S₀ := min (min δ (η / 2)) (2 * b / e)
    have hS₀_pos : 0 < S₀ := lt_min (lt_min hδ (half_pos hη)) (div_pos (by positivity) he.1)
    have hS₀_le_δ : S₀ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    refine ⟨S₀, u', v', hS₀_pos, min_le_right _ _,
      mild_mono hm1 (Icc_subset_Icc_right (by linarith)),
      mild_mono hm2 (Icc_subset_Icc_right (by linarith)),
      fun t ht => hbd t ⟨ht.1, by linarith [ht.2]⟩,
      fun t ht => hηb ⟨by
        have hS₀_le_η : S₀ ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        linarith [ht.2, hS₀_le_η, hη], ⟨ht.1, ht.2.le.trans hS₀_le_δ⟩⟩⟩
  have hΩ_bdd : BddAbove Ω := ⟨2 * b / e, fun _ ⟨_, _, hg⟩ => hg.2.1⟩
  set T_end := sSup Ω
  have hT_pos : 0 < T_end := by obtain ⟨S, u, v, hg⟩ := hΩ_ne; exact lt_of_lt_of_le hg.1 (le_csSup hΩ_bdd ⟨u, v, hg⟩)
  have hT_le : T_end ≤ 2 * b / e := csSup_le hΩ_ne fun _ ⟨_, _, hg⟩ => hg.2.1
  have hpick : ∀ t : ℝ, t < T_end → ∃ S ∈ Ω, t < S := fun t ht => exists_lt_of_lt_csSup hΩ_ne ht
  have hop_ex : ∃ u_op v_op : ℝ → X,
      ∀ {S : ℝ} {u v : ℝ → X}, Good S u v → ∀ t ∈ Icc 0 S, t < T_end →
        u_op t = u t ∧ v_op t = v t := by
    let u_op : ℝ → X := fun t => if h : t < T_end then (Classical.choose (hpick t h).choose_spec.1) t else u₀
    let v_op : ℝ → X := fun t => if h : t < T_end then (Classical.choose (Classical.choose_spec (hpick t h).choose_spec.1)) t else v₀
    refine ⟨u_op, v_op, fun {S u v} hg t ht htT => ?_⟩
    have hspec := Classical.choose_spec (Classical.choose_spec (hpick t htT).choose_spec.1)
    simp only [u_op, v_op, dite_eq_left htT]
    rcases le_total (hpick t htT).choose S with hle | hle
    · exact coupled_unique_in_ball ip n he_m hspec.1.le
        hspec.2.2.1 hspec.2.2.2.1
        (mild_mono hg.2.2.1 (Icc_subset_Icc_right hle))
        (mild_mono hg.2.2.2.1 (Icc_subset_Icc_right hle))
        hspec.2.2.2.2.1 (fun r hr => hg.2.2.2.2.1 r ⟨hr.1, hr.2.trans hle⟩)
        t ⟨ht.1, (hpick t htT).choose_spec.2.le⟩
    · have h := coupled_unique_in_ball ip n he_m hg.1.le
        hg.2.2.1 hg.2.2.2.1
        (mild_mono hspec.2.2.1 (Icc_subset_Icc_right hle))
        (mild_mono hspec.2.2.2.1 (Icc_subset_Icc_right hle))
        hg.2.2.2.2.1 (fun r hr => hspec.2.2.2.2.1 r ⟨hr.1, hr.2.trans hle⟩)
        t ht
      exact ⟨h.1.symm, h.2.symm⟩
  obtain ⟨u_op, v_op, hagree⟩ := hop_ex
  have hdom_op : ∀ t ∈ Ico 0 T_end,
      ‖u_op t‖ < ip.R_inc / 2 ∧ ‖v_op t‖ < ip.R_inc / 2 ∧
      avg (u_op t) ∈ Ioo (-(2 * Real.sqrt b)) ρ := fun t ht => by
    obtain ⟨S, hSΩ, htS⟩ := hpick t ht.2
    obtain ⟨u, v, hg⟩ := hSΩ
    obtain ⟨he1, he2⟩ := hagree hg t ⟨ht.1, htS.le⟩ ht.2
    rw [he1, he2]
    have haug : ∀ r ∈ Icc 0 S, avg (u r) ∈ Icc (-(2 * Real.sqrt b)) ρ := fun r hr => by
      refine ⟨(hGood_u_ge hg r hr).le, ?_⟩
      by_cases hrS : r < S
      · exact (hg.2.2.2.2.2 r ⟨hr.1, hrS⟩).2.le
      · have hrS_eq : r = S := le_antisymm hr.2 (le_of_not_gt hrS)
        rw [hrS_eq]
        have ht1 : Tendsto (fun q => avgCLM (u q)) (𝓝[<] S) (𝓝 (avg (u S))) := by
          have hmem : Icc 0 S ∈ 𝓝[<] S := by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hg.1), self_mem_nhdsWithin] with q hq1 hq2
            exact ⟨hq1.le, hq2.le⟩
          exact avgCLM.continuous.continuousAt.tendsto.comp
            ((hg.2.2.1.2.1 S ⟨hg.1.le, le_rfl⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem)))
        exact le_of_tendsto ht1 (by filter_upwards [Ioo_mem_nhdsLT hg.1] with q hq; exact (hg.2.2.2.2.2 q ⟨hq.1.le, hq.2⟩).2.le)
    obtain ⟨h1, h2⟩ := hnorm_from_Q hg.1.le hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 haug t ⟨ht.1, htS.le⟩
    exact ⟨h1, h2, hg.2.2.2.2.2 t ⟨ht.1, htS⟩⟩
  have hF_bd : ∀ t ∈ Ico 0 T_end, ‖F p n e (u_op t) (v_op t)‖ ≤
      ‖F p n e 0 0‖ + ip.L_F_e * (ip.R_inc / 2) := fun t ht => by
    obtain ⟨hu, hv, _⟩ := hdom_op t ht
    have h0 : ‖(0 : X)‖ < ip.R_inc := by simpa using ip.hR_inc_pos
    have hlt_u : ‖u_op t‖ < ip.R_inc := by linarith [hu, ip.hR_inc_pos]
    have hlt_v : ‖v_op t‖ < ip.R_inc := by linarith [hv, ip.hR_inc_pos]
    have hd := ip.hF_lip n e he_m (u_op t) (v_op t) 0 0 hlt_u hlt_v h0 h0
    simp only [sub_zero] at hd
    have htri : ‖F p n e (u_op t) (v_op t)‖ ≤ ‖F p n e 0 0‖ + ‖F p n e (u_op t) (v_op t) - F p n e 0 0‖ := by
      have := norm_add_le (F p n e 0 0) (F p n e (u_op t) (v_op t) - F p n e 0 0)
      rwa [add_sub_cancel] at this
    exact htri.trans (add_le_add le_rfl (hd.trans (mul_le_mul_of_nonneg_left (max_le hu.le hv.le) (by linarith [ip.hL_F_e_ge]))))
  have hG_bd : ∀ t ∈ Ico 0 T_end, ‖e • G p n e (u_op t) (v_op t)‖ ≤
      e * (‖G p n e 0 0‖ + ip.L_G_e * (ip.R_inc / 2)) := fun t ht => by
    obtain ⟨hu, hv, _⟩ := hdom_op t ht
    have h0 : ‖(0 : X)‖ < ip.R_inc := by simpa using ip.hR_inc_pos
    have hlt_u : ‖u_op t‖ < ip.R_inc := by linarith [hu, ip.hR_inc_pos]
    have hlt_v : ‖v_op t‖ < ip.R_inc := by linarith [hv, ip.hR_inc_pos]
    have hd := ip.hG_lip n e he_m (u_op t) (v_op t) 0 0 hlt_u hlt_v h0 h0
    simp only [sub_zero] at hd
    have htri : ‖G p n e (u_op t) (v_op t)‖ ≤ ‖G p n e 0 0‖ + ‖G p n e (u_op t) (v_op t) - G p n e 0 0‖ := by
      have := norm_add_le (G p n e 0 0) (G p n e (u_op t) (v_op t) - G p n e 0 0)
      rwa [add_sub_cancel] at this
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos he.1]
    exact mul_le_mul_of_nonneg_left
      (htri.trans (add_le_add le_rfl (hd.trans (mul_le_mul_of_nonneg_left (max_le hu.le hv.le) (by linarith [ip.hL_G_e_ge]))))) he.1.le
  have hmu_op : mild p n 1 0 (Ico 0 T_end) u₀ (fun t => F p n e (u_op t) (v_op t)) u_op := by
    refine ⟨by obtain ⟨S, ⟨u, v, hg⟩, h0S⟩ := hpick 0 hT_pos; rw [(hagree hg 0 ⟨le_rfl, h0S.le⟩ hT_pos).1, hg.2.2.1.1],
      ?_, fun t ht => ?_⟩
    · intro t ht
      obtain ⟨S, ⟨u, v, hg⟩, htS⟩ := hpick t ht.2
      have hmem : Icc 0 S ∈ 𝓝[Ico 0 T_end] t := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htS), self_mem_nhdsWithin] with r hr1 hr2
        exact ⟨hr2.1, hr1.le⟩
      exact ((hg.2.2.1.2.1 t ⟨ht.1, htS.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (by filter_upwards [hmem, self_mem_nhdsWithin] with r hr1 hr2; exact (hagree hg r hr1 hr2.2).1)
        (hagree hg t ⟨ht.1, htS.le⟩ ht.2).1
    · obtain ⟨S, ⟨u, v, hg⟩, htS⟩ := hpick t ht.2
      obtain ⟨hp, hi, heq⟩ := hg.2.2.1.2.2 t ⟨ht.1, htS.le⟩
      have hfeq : ∀ r ∈ Icc 0 t,
          heat p (1 * (t - r)) (F p n e (u_op r) (v_op r)) = heat p (1 * (t - r)) (F p n e (u r) (v r)) :=
        fun r hr => by
          obtain ⟨h1, h2⟩ := hagree hg r ⟨hr.1, hr.2.trans htS.le⟩ (lt_of_le_of_lt hr.2 ht.2)
          rw [h1, h2]
      have hEq_int :
          (∫ r in (0 : ℝ)..t, heat p (1 * (t - r)) (F p n e (u_op r) (v_op r))) =
          (∫ r in (0 : ℝ)..t, heat p (1 * (t - r)) (F p n e (u r) (v r))) :=
        intervalIntegral.integral_congr fun r hr => by rw [uIcc_of_le ht.1] at hr; exact hfeq r hr
      refine ⟨by rw [(hagree hg t ⟨ht.1, htS.le⟩ ht.2).1]; exact hp, ?_, ?_⟩
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hi ⊢
        exact hi.congr_fun (fun r hr => (hfeq r ⟨hr.1.le, hr.2⟩).symm) measurableSet_Ioc
      · rw [(hagree hg t ⟨ht.1, htS.le⟩ ht.2).1, heq, hEq_int]
  have hmv_op : mild p n e 0 (Ico 0 T_end) v₀ (fun t => e • G p n e (u_op t) (v_op t)) v_op := by
    refine ⟨by obtain ⟨S, ⟨u, v, hg⟩, h0S⟩ := hpick 0 hT_pos; rw [(hagree hg 0 ⟨le_rfl, h0S.le⟩ hT_pos).2, hg.2.2.2.1.1],
      ?_, fun t ht => ?_⟩
    · intro t ht
      obtain ⟨S, ⟨u, v, hg⟩, htS⟩ := hpick t ht.2
      have hmem : Icc 0 S ∈ 𝓝[Ico 0 T_end] t := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htS), self_mem_nhdsWithin] with r hr1 hr2
        exact ⟨hr2.1, hr1.le⟩
      exact ((hg.2.2.2.1.2.1 t ⟨ht.1, htS.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (by filter_upwards [hmem, self_mem_nhdsWithin] with r hr1 hr2; exact (hagree hg r hr1 hr2.2).2)
        (hagree hg t ⟨ht.1, htS.le⟩ ht.2).2
    · obtain ⟨S, ⟨u, v, hg⟩, htS⟩ := hpick t ht.2
      obtain ⟨hp, hi, heq⟩ := hg.2.2.2.1.2.2 t ⟨ht.1, htS.le⟩
      have hfeq : ∀ r ∈ Icc 0 t,
          heat p (e * (t - r)) (e • G p n e (u_op r) (v_op r)) = heat p (e * (t - r)) (e • G p n e (u r) (v r)) :=
        fun r hr => by
          obtain ⟨h1, h2⟩ := hagree hg r ⟨hr.1, hr.2.trans htS.le⟩ (lt_of_le_of_lt hr.2 ht.2)
          rw [h1, h2]
      have hEq_int :
          (∫ r in (0 : ℝ)..t, heat p (e * (t - r)) (e • G p n e (u_op r) (v_op r))) =
          (∫ r in (0 : ℝ)..t, heat p (e * (t - r)) (e • G p n e (u r) (v r))) :=
        intervalIntegral.integral_congr fun r hr => by rw [uIcc_of_le ht.1] at hr; exact hfeq r hr
      refine ⟨by rw [(hagree hg t ⟨ht.1, htS.le⟩ ht.2).2]; exact hp, ?_, ?_⟩
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hi ⊢
        exact hi.congr_fun (fun r hr => (hfeq r ⟨hr.1.le, hr.2⟩).symm) measurableSet_Ioc
      · rw [(hagree hg t ⟨ht.1, htS.le⟩ ht.2).2, heq, hEq_int]
  -- Limits at `T_end` via `mild_holder_half`:
  have hF_c_op : ContinuousOn (fun t => F p n e (u_op t) (v_op t)) (Ico 0 T_end) := fun t ht => by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    have hK : 0 < ip.L_F_e := by linarith [ip.hL_F_e_ge]
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hmu_op.2.1 t ht) (ε / ip.L_F_e) (div_pos hε hK)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hmv_op.2.1 t ht) (ε / ip.L_F_e) (div_pos hε hK)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr hd => ?_⟩
    rw [dist_eq_norm]
    refine (ip.hF_lip n e he_m _ _ _ _ (by linarith [(hdom_op r hr).1, ip.hR_inc_pos])
      (by linarith [(hdom_op r hr).2.1, ip.hR_inc_pos])
      (by linarith [(hdom_op t ht).1, ip.hR_inc_pos])
      (by linarith [(hdom_op t ht).2.1, ip.hR_inc_pos])).trans_lt ?_
    have hd1 := hb₁ hr (lt_of_lt_of_le hd (min_le_left _ _))
    have hd2 := hb₂ hr (lt_of_lt_of_le hd (min_le_right _ _))
    rw [dist_eq_norm] at hd1 hd2
    exact (mul_lt_mul_of_pos_left (max_lt hd1 hd2) hK).trans_eq (mul_div_cancel₀ _ hK.ne')
  have hG_c_op : ContinuousOn (fun t => e • G p n e (u_op t) (v_op t)) (Ico 0 T_end) :=
    (continuous_const_smul e).comp_continuousOn fun t ht => by
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      have hK : 0 < ip.L_G_e := by linarith [ip.hL_G_e_ge]
      obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hmu_op.2.1 t ht) (ε / ip.L_G_e) (div_pos hε hK)
      obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hmv_op.2.1 t ht) (ε / ip.L_G_e) (div_pos hε hK)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr hd => ?_⟩
      rw [dist_eq_norm]
      refine (ip.hG_lip n e he_m _ _ _ _ (by linarith [(hdom_op r hr).1, ip.hR_inc_pos])
        (by linarith [(hdom_op r hr).2.1, ip.hR_inc_pos])
        (by linarith [(hdom_op t ht).1, ip.hR_inc_pos])
        (by linarith [(hdom_op t ht).2.1, ip.hR_inc_pos])).trans_lt ?_
      have hd1 := hb₁ hr (lt_of_lt_of_le hd (min_le_left _ _))
      have hd2 := hb₂ hr (lt_of_lt_of_le hd (min_le_right _ _))
      rw [dist_eq_norm] at hd1 hd2
      exact (mul_lt_mul_of_pos_left (max_lt hd1 hd2) hK).trans_eq (mul_div_cancel₀ _ hK.ne')
  have hMF_nn : 0 ≤ ‖F p n e 0 0‖ + ip.L_F_e * (ip.R_inc / 2) :=
    add_nonneg (norm_nonneg _) (mul_nonneg (by linarith [ip.hL_F_e_ge]) (by linarith [ip.hR_inc_pos]))
  have hMG_nn : 0 ≤ e * (‖G p n e 0 0‖ + ip.L_G_e * (ip.R_inc / 2)) :=
    mul_nonneg he.1.le (add_nonneg (norm_nonneg _) (mul_nonneg (by linarith [ip.hL_G_e_ge]) (by linarith [ip.hR_inc_pos])))
  obtain ⟨Cu, hCu, hu_hold⟩ := mild_holder_half one_pos (by linarith : (0 : ℝ) < T_end / 2) (by linarith)
    hMF_nn hmu_op hF_c_op hF_bd
  obtain ⟨Cv, hCv, hv_hold⟩ := mild_holder_half he.1 (by linarith : (0 : ℝ) < T_end / 2) (by linarith)
    hMG_nn hmv_op hG_c_op hG_bd
  obtain ⟨uT, huT⟩ := exists_tendsto_nhdsLT_of_holder hT_pos hCu hu_hold
  obtain ⟨vT, hvT⟩ := exists_tendsto_nhdsLT_of_holder hT_pos hCv hv_hold
  let u_cl : ℝ → X := fun t => if t < T_end then u_op t else uT
  let v_cl : ℝ → X := fun t => if t < T_end then v_op t else vT
  have huT_le : ‖uT‖ ≤ ip.R_inc / 2 :=
    le_of_tendsto huT.norm (by filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht; exact (hdom_op t ⟨ht.1.le, ht.2⟩).1.le)
  have hvT_le : ‖vT‖ ≤ ip.R_inc / 2 :=
    le_of_tendsto hvT.norm (by filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht; exact (hdom_op t ⟨ht.1.le, ht.2⟩).2.1.le)
  have hcl_bd : ∀ t ∈ Icc 0 T_end, ‖u_cl t‖ < ip.R_inc ∧ ‖v_cl t‖ < ip.R_inc := fun t ht => by
    by_cases htT : t < T_end
    · simp only [u_cl, v_cl, ite_eq_left htT]
      exact ⟨by linarith [(hdom_op t ⟨ht.1, htT⟩).1, ip.hR_inc_pos],
             by linarith [(hdom_op t ⟨ht.1, htT⟩).2.1, ip.hR_inc_pos]⟩
    · simp only [u_cl, v_cl, ite_eq_right htT]
      exact ⟨by linarith [huT_le, ip.hR_inc_pos], by linarith [hvT_le, ip.hR_inc_pos]⟩
  have hcl_cont : ContinuousOn u_cl (Icc 0 T_end) ∧ ContinuousOn v_cl (Icc 0 T_end) :=
    ⟨continuousOn_extend_right_Ico hmu_op.2.1 huT, continuousOn_extend_right_Ico hmv_op.2.1 hvT⟩
  have hcl_mild : mild p n 1 0 (Icc 0 T_end) u₀ (fun t => F p n e (u_cl t) (v_cl t)) u_cl ∧
      mild p n e 0 (Icc 0 T_end) v₀ (fun t => e • G p n e (u_cl t) (v_cl t)) v_cl := by
    have hF_c_cl : ContinuousOn (fun r => F p n e (u_cl r) (v_cl r)) (Icc 0 T_end) := fun r hr => by
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      have hK : 0 < ip.L_F_e := by linarith [ip.hL_F_e_ge]
      obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hcl_cont.1 r hr) (ε / ip.L_F_e) (div_pos hε hK)
      obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hcl_cont.2 r hr) (ε / ip.L_F_e) (div_pos hε hK)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hd => ?_⟩
      rw [dist_eq_norm]
      refine (ip.hF_lip n e he_m _ _ _ _ (hcl_bd s hs).1 (hcl_bd s hs).2 (hcl_bd r hr).1 (hcl_bd r hr).2).trans_lt ?_
      have hd1 := hb₁ hs (lt_of_lt_of_le hd (min_le_left _ _))
      have hd2 := hb₂ hs (lt_of_lt_of_le hd (min_le_right _ _))
      rw [dist_eq_norm] at hd1 hd2
      exact (mul_lt_mul_of_pos_left (max_lt hd1 hd2) hK).trans_eq (mul_div_cancel₀ _ hK.ne')
    have hG_c_cl : ContinuousOn (fun r => e • G p n e (u_cl r) (v_cl r)) (Icc 0 T_end) :=
      (continuous_const_smul e).comp_continuousOn fun r hr => by
        rw [Metric.continuousWithinAt_iff]; intro ε hε
        have hK : 0 < ip.L_G_e := by linarith [ip.hL_G_e_ge]
        obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hcl_cont.1 r hr) (ε / ip.L_G_e) (div_pos hε hK)
        obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hcl_cont.2 r hr) (ε / ip.L_G_e) (div_pos hε hK)
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hd => ?_⟩
        rw [dist_eq_norm]
        refine (ip.hG_lip n e he_m _ _ _ _ (hcl_bd s hs).1 (hcl_bd s hs).2 (hcl_bd r hr).1 (hcl_bd r hr).2).trans_lt ?_
        have hd1 := hb₁ hs (lt_of_lt_of_le hd (min_le_left _ _))
        have hd2 := hb₂ hs (lt_of_lt_of_le hd (min_le_right _ _))
        rw [dist_eq_norm] at hd1 hd2
        exact (mul_lt_mul_of_pos_left (max_lt hd1 hd2) hK).trans_eq (mul_div_cancel₀ _ hK.ne')
    have hm1_cl : mild p n 1 0 (Ico 0 T_end) u₀ (fun t => F p n e (u_cl t) (v_cl t)) u_cl := by
      refine ⟨by simp [u_cl, hT_pos, hmu_op.1], hcl_cont.1.mono Ico_subset_Icc_self, fun t ht => ?_⟩
      obtain ⟨hp, hi, heq⟩ := hmu_op.2.2 t ht
      have hfeq : ∀ r ∈ Icc 0 t,
          heat p (1 * (t - r)) (F p n e (u_cl r) (v_cl r)) = heat p (1 * (t - r)) (F p n e (u_op r) (v_op r)) :=
        fun r hr => by simp [u_cl, v_cl, lt_of_le_of_lt hr.2 ht.2]
      have hEq_int :
          (∫ r in (0 : ℝ)..t, heat p (1 * (t - r)) (F p n e (u_cl r) (v_cl r))) =
          (∫ r in (0 : ℝ)..t, heat p (1 * (t - r)) (F p n e (u_op r) (v_op r))) :=
        intervalIntegral.integral_congr fun r hr => by rw [uIcc_of_le ht.1] at hr; exact hfeq r hr
      refine ⟨by simp [u_cl, ht.2, hp], ?_, ?_⟩
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hi ⊢
        exact hi.congr_fun (fun r hr => (hfeq r ⟨hr.1.le, hr.2⟩).symm) measurableSet_Ioc
      · simp only [u_cl, ite_eq_left ht.2]; rw [heq, hEq_int]
    have hm2_cl : mild p n e 0 (Ico 0 T_end) v₀ (fun t => e • G p n e (u_cl t) (v_cl t)) v_cl := by
      refine ⟨by simp [v_cl, hT_pos, hmv_op.1], hcl_cont.2.mono Ico_subset_Icc_self, fun t ht => ?_⟩
      obtain ⟨hp, hi, heq⟩ := hmv_op.2.2 t ht
      have hfeq : ∀ r ∈ Icc 0 t,
          heat p (e * (t - r)) (e • G p n e (u_cl r) (v_cl r)) = heat p (e * (t - r)) (e • G p n e (u_op r) (v_op r)) :=
        fun r hr => by simp [u_cl, v_cl, lt_of_le_of_lt hr.2 ht.2]
      have hEq_int :
          (∫ r in (0 : ℝ)..t, heat p (e * (t - r)) (e • G p n e (u_cl r) (v_cl r))) =
          (∫ r in (0 : ℝ)..t, heat p (e * (t - r)) (e • G p n e (u_op r) (v_op r))) :=
        intervalIntegral.integral_congr fun r hr => by rw [uIcc_of_le ht.1] at hr; exact hfeq r hr
      refine ⟨by simp [v_cl, ht.2, hp], ?_, ?_⟩
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hi ⊢
        exact hi.congr_fun (fun r hr => (hfeq r ⟨hr.1.le, hr.2⟩).symm) measurableSet_Ioc
      · simp only [v_cl, ite_eq_left ht.2]; rw [heq, hEq_int]
    exact ⟨mild_extend_right_Ico zero_le_one hT_pos hm1_cl hcl_cont.1 hF_c_cl,
      mild_extend_right_Ico he.1.le hT_pos hm2_cl hcl_cont.2 hG_c_cl⟩
  -- Extend strictly past `T_end`:
  obtain ⟨δ, hδ_pos, u_ext, v_ext, hagr_ext, hm1_ext, hm2_ext, hbd_ext⟩ :=
    coupled_mild_continue_past ip n he_m hT_pos.le hcl_mild.1 hcl_mild.2
      (fun t ht => (hcl_bd t ht).1) (fun t ht => (hcl_bd t ht).2)
  have havg_end_le : avg (u_cl T_end) ≤ ρ := by
    change avg (if T_end < T_end then u_op T_end else uT) ≤ ρ
    rw [ite_eq_right (lt_irrefl T_end)]
    exact le_of_tendsto (avgCLM.continuous.continuousAt.tendsto.comp huT)
      (by filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht; exact (hdom_op t ⟨ht.1.le, ht.2⟩).2.2.2.le)
  have hterm : avg (u_cl T_end) = ρ ∨ (e * T_end = 2 * b ∧ avg (u_cl T_end) ≤ ρ) := by
    by_cases hT_eq : T_end = 2 * b / e
    · exact Or.inr ⟨by rw [hT_eq, mul_div_cancel₀ _ he.1.ne'], havg_end_le⟩
    · have hT_lt : T_end < 2 * b / e := lt_of_le_of_ne hT_le hT_eq
      left; by_contra hne
      have havg_lt : avg (u_cl T_end) < ρ := lt_of_le_of_ne havg_end_le hne
      have havg_gt : -(2 * Real.sqrt b) < avg (u_cl T_end) := by
        have hg_cl : Good T_end u_cl v_cl :=
          ⟨hT_pos, hT_le, hcl_mild.1, hcl_mild.2, hcl_bd, fun t ht => by
            simp only [u_cl, ite_eq_left ht.2]; exact (hdom_op t ht).2.2⟩
        exact hGood_u_ge hg_cl T_end ⟨hT_pos.le, le_rfl⟩
      have ha_c : ContinuousOn (fun t => avg (u_ext t)) (Icc 0 (T_end + δ)) :=
        avgCLM.continuous.comp_continuousOn hm1_ext.2.1
      have hmem : avg (u_ext T_end) ∈ Ioo (-(2 * Real.sqrt b)) ρ := by
        rw [(hagr_ext T_end ⟨hT_pos.le, le_rfl⟩).1]; exact ⟨havg_gt, havg_lt⟩
      obtain ⟨η, hη, hηb⟩ := Metric.mem_nhdsWithin_iff.mp
        (ha_c.continuousWithinAt ⟨hT_pos.le, by linarith⟩ |>.eventually (isOpen_Ioo.mem_nhds hmem))
      set S' := min (T_end + min (δ / 2) (η / 2)) (2 * b / e)
      have hS'_gt : T_end < S' := lt_min (by linarith [lt_min (half_pos hδ_pos) (half_pos hη)]) hT_lt
      have hS'_le_ext : S' ≤ T_end + δ := (min_le_left _ _).trans (by linarith [min_le_left (δ / 2) (η / 2)])
      have hg' : Good S' u_ext v_ext :=
        ⟨by linarith, min_le_right _ _,
         mild_mono hm1_ext (Icc_subset_Icc_right hS'_le_ext),
         mild_mono hm2_ext (Icc_subset_Icc_right hS'_le_ext),
         fun t ht => hbd_ext t ⟨ht.1, ht.2.trans hS'_le_ext⟩,
         fun t ht => by
           by_cases htT : t < T_end
           · rw [(hagr_ext t ⟨ht.1, htT.le⟩).1]; simp only [u_cl, ite_eq_left htT]
             exact (hdom_op t ⟨ht.1, htT⟩).2.2
           · have hge : T_end ≤ t := le_of_not_gt htT
             have hS'_le_η : S' ≤ T_end + η / 2 :=
               (min_le_left (T_end + min (δ / 2) (η / 2)) (2 * b / e)).trans
                 (by linarith [min_le_right (δ / 2) (η / 2)])
             exact hηb ⟨by
               rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
               linarith [ht.2, hS'_le_η, hη], ⟨ht.1, ht.2.le.trans hS'_le_ext⟩⟩⟩
      have hle := le_csSup hΩ_bdd ⟨u_ext, v_ext, hg'⟩
      linarith
  refine ⟨T_end, ⟨hT_pos, hT_le⟩, T_end + δ, by linarith, u_ext, v_ext,
    hm1_ext, hm2_ext,
    fun t ht => ⟨(hbd_ext t ht).1, (hbd_ext t ht).2, ip.hsafe_ball e he_m _ _ (hbd_ext t ht).1 (hbd_ext t ht).2⟩,
    fun t ht => by rw [(hagr_ext t ⟨ht.1, ht.2.le⟩).1]; simp only [u_cl, ite_eq_left ht.2]; exact (hdom_op t ht).2.2,
    ?_⟩
  rw [(hagr_ext T_end ⟨hT_pos.le, le_rfl⟩).1]
  exact hterm

end FoldExit.Incoming
