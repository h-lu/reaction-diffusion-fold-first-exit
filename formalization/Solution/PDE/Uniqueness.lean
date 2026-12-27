module

public import Solution.PDE.Mild
public import Solution.Spectral.Bridge
public import Solution.Airy.PoleLimit

public section

/-! # Uniqueness for Mild Solutions, PDE/Galerkin Runs, and Coefficient Problems

Standalone helper suite (not added as hypotheses to any frozen target statement):
- `mild_sub`, `mild_zero_of_linear_bound`, `mild_unique_coupled`, `mild_unique_locallyLipschitz`
- Headline run uniqueness for **any** rank `n : ℕ` (including PDE `n = 0`):
  - `run_unique_common_T`
  - `run_unique_common_interval`
  - `run_unique_hit_time`
  - `run_unique_exit`
- Auxiliary uniqueness helpers:
  - `reduced_unique`, `frozen_unique`, `innerSource_unique`, `innerSource_unique_of_chartOK`
  - `polePart_unique`, `quadratures_unique`, `fastCorrection_unique`
  - `finitePart_unique_of_injective`, `third_unique_of_injective`
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff
namespace FoldExit.PDE

open FoldExit.Spectral

/-! ### Core mild solution uniqueness engines -/

private lemma heat_sub_eq (p : Model) {s : ℝ} (hs : 0 ≤ s) (u v : X) :
    heat p s (u - v) = heat p s u - heat p s v := by
  ext j
  rw [heat_apply p s hs]
  change Real.exp (-μ p j * s) * (u j - v j) = (heat p s u) j - (heat p s v) j
  rw [heat_apply p s hs, heat_apply p s hs]; ring

private lemma heat_zero_vec (p : Model) {s : ℝ} (hs : 0 ≤ s) : heat p s 0 = 0 := by
  ext j; rw [heat_apply p s hs]; simp

private lemma neBot_nhdsWithin_Ico {a b : ℝ} (h : a < b) : (𝓝[Ico a b] b).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h.ne]
  exact ⟨h.le, le_rfl⟩

private lemma proj_zero_eq_zero (n : ℕ) : proj n 0 = 0 := by
  ext j; simp [proj_apply]

theorem mild_sub {p : Model} {n : ℕ} {d s : ℝ} {I : Set ℝ} {y₀ : X}
    {b₁ b₂ y₁ y₂ : ℝ → X} (hd : 0 ≤ d) (hsI : ∀ t ∈ I, s ≤ t)
    (h₁ : mild p n d s I y₀ b₁ y₁) (h₂ : mild p n d s I y₀ b₂ y₂) :
    mild p n d s I 0 (fun t => b₁ t - b₂ t) (fun t => y₁ t - y₂ t) := by
  refine ⟨by change y₁ s - y₂ s = 0; rw [h₁.1, h₂.1, sub_self], h₁.2.1.sub h₂.2.1, fun t ht => ?_⟩
  have hst : s ≤ t := hsI t ht
  obtain ⟨hp1, hi1, he1⟩ := h₁.2.2 t ht
  obtain ⟨hp2, hi2, he2⟩ := h₂.2.2 t ht
  have hk_ae : ∀ r ∈ uIoc s t,
      heat p (d * (t - r)) (b₁ r - b₂ r) =
      heat p (d * (t - r)) (b₁ r) - heat p (d * (t - r)) (b₂ r) := fun r hr => by
    rw [uIoc_of_le hst] at hr
    exact heat_sub_eq p (mul_nonneg hd (sub_nonneg.mpr hr.2)) (b₁ r) (b₂ r)
  have hi_sub : IntervalIntegrable (fun r => heat p (d * (t - r)) (b₁ r - b₂ r)) volume s t :=
    (hi1.sub hi2).congr fun r hr => (hk_ae r hr).symm
  refine ⟨?_, hi_sub, ?_⟩
  · dsimp only
    rw [← projCLM_eq_proj, map_sub, projCLM_eq_proj, projCLM_eq_proj, hp1, hp2]
  · dsimp only
    rw [heat_zero_vec p (mul_nonneg hd (sub_nonneg.mpr hst)), zero_add,
      intervalIntegral.integral_congr_ae (Eventually.of_forall hk_ae),
      intervalIntegral.integral_sub hi1 hi2, he1, he2]
    abel

theorem mild_zero_of_linear_bound {p : Model} {n : ℕ} {d s T M : ℝ}
    {b y : ℝ → X} (hd : 0 ≤ d) (hsT : s ≤ T) (hM : 0 ≤ M)
    (hy : mild p n d s (Icc s T) 0 b y)
    (hb : ∀ t ∈ Ioo s T, ‖b t‖ ≤ M * ‖y t‖) :
    ∀ t ∈ Icc s T, y t = 0 := by
  let S : Set ℝ := {t ∈ Icc s T | ∀ r ∈ Icc s t, y r = 0}
  have hs_mem : s ∈ S := ⟨⟨le_rfl, hsT⟩, fun r hr => by rw [le_antisymm hr.2 hr.1, hy.1]⟩
  have hS_ne : S.Nonempty := ⟨s, hs_mem⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ ht => ht.1.2⟩
  set t₀ := sSup S
  have ht₀_lo : s ≤ t₀ := le_csSup hS_bdd hs_mem
  have ht₀_hi : t₀ ≤ T := csSup_le hS_ne fun _ ht => ht.1.2
  have ht₀_mem : t₀ ∈ S := by
    refine ⟨⟨ht₀_lo, ht₀_hi⟩, fun r hr => ?_⟩
    by_cases hlt : r < t₀
    · obtain ⟨t, htS, hrt⟩ := exists_lt_of_lt_csSup hS_ne hlt
      exact htS.2 r ⟨hr.1, hrt.le⟩
    · have hreq : r = t₀ := le_antisymm hr.2 (le_of_not_gt hlt)
      rw [hreq]
      by_cases hse : s = t₀
      · rw [← hse, hy.1]
      · have hsr : s < t₀ := lt_of_le_of_ne ht₀_lo hse
        have : (𝓝[Ico s t₀] t₀).NeBot := neBot_nhdsWithin_Ico hsr
        have h0_ev : y =ᶠ[𝓝[Ico s t₀] t₀] fun _ => (0 : X) :=
          eventually_of_mem self_mem_nhdsWithin fun τ hτ => by
            obtain ⟨t, htS, hτt⟩ := exists_lt_of_lt_csSup hS_ne hτ.2
            exact htS.2 τ ⟨hτ.1, hτt.le⟩
        have hsub : Ico s t₀ ⊆ Icc s T := fun τ hτ => ⟨hτ.1, hτ.2.le.trans ht₀_hi⟩
        exact tendsto_nhds_unique ((hy.2.1 t₀ ⟨ht₀_lo, ht₀_hi⟩).mono hsub).tendsto
          (tendsto_const_nhds.congr' (h0_ev.mono fun _ h => h.symm))
  suffices hT : t₀ = T by rw [← hT]; exact ht₀_mem.2
  by_contra hne
  have hlt : t₀ < T := lt_of_le_of_ne ht₀_hi hne
  set δ := min (T - t₀) (1 / (2 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hlt) (by positivity)
  have ht₁_hi : t₀ + δ ≤ T := by linarith [min_le_left (T - t₀) (1 / (2 * (M + 1)))]
  have hrest : mild p n d t₀ (Icc t₀ (t₀ + δ)) 0 b y := by
    have hr := mild_restrict_right hd ht₀_lo ht₀_hi hy
    rw [ht₀_mem.2 t₀ ⟨ht₀_lo, le_rfl⟩] at hr
    exact mild_mono hr (Icc_subset_Icc_right ht₁_hi)
  obtain ⟨tmax, htmax_mem, htmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith : t₀ ≤ t₀ + δ))
      (continuous_norm.comp_continuousOn hrest.2.1)
  set K := ‖y tmax‖
  have hK_nn : 0 ≤ K := norm_nonneg _
  have hK_bd : K ≤ (M * δ) * K := by
    obtain ⟨_, _, heq⟩ := hrest.2.2 tmax htmax_mem
    dsimp only at heq
    have hdt0 : 0 ≤ d * (tmax - t₀) := mul_nonneg hd (sub_nonneg.mpr htmax_mem.1)
    have hnorm_eq : K = ‖∫ r in t₀..tmax, heat p (d * (tmax - r)) (b r)‖ := by
      change ‖y tmax‖ = _; rw [heq, heat_zero_vec p hdt0, zero_add]
    rw [hnorm_eq]
    calc ‖∫ r in t₀..tmax, heat p (d * (tmax - r)) (b r)‖
        ≤ ∫ _r in t₀..tmax, M * K :=
          intervalIntegral.norm_integral_le_of_norm_le htmax_mem.1 (by
            filter_upwards [compl_mem_ae_iff.mpr (measure_singleton tmax)] with r hr_ne hr_mem
            have hsr : s < r := lt_of_le_of_lt ht₀_lo hr_mem.1
            have hrT : r < T := (lt_of_le_of_ne hr_mem.2 hr_ne).trans_le (htmax_mem.2.trans ht₁_hi)
            have hdt : 0 ≤ d * (tmax - r) := mul_nonneg hd (sub_nonneg.mpr hr_mem.2)
            calc ‖heat p (d * (tmax - r)) (b r)‖
                ≤ ‖b r‖ := norm_heat_le p hdt _
              _ ≤ M * ‖y r‖ := hb r ⟨hsr, hrT⟩
              _ ≤ M * K := mul_le_mul_of_nonneg_left (htmax ⟨hr_mem.1.le, hr_mem.2.trans htmax_mem.2⟩) hM)
            (Continuous.intervalIntegrable continuous_const _ _)
      _ = (M * K) * (tmax - t₀) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ (M * δ) * K := by nlinarith [htmax_mem.2, mul_nonneg hM hK_nn]
      _ = (M * δ) * ‖∫ r in t₀..tmax, heat p (d * (tmax - r)) (b r)‖ := by rw [hnorm_eq]
  have hMδ_lt : M * δ < 1 := by
    have hδ2 : δ ≤ 1 / (2 * (M + 1)) := min_le_right _ _
    have hmul : (M + 1) * (1 / (2 * (M + 1))) = 1 / 2 := by field_simp
    nlinarith
  have hK0 : K = 0 := by nlinarith
  have ht₁_mem : t₀ + δ ∈ S := by
    refine ⟨⟨by linarith, ht₁_hi⟩, fun r hr => ?_⟩
    by_cases hrt : r ≤ t₀
    · exact ht₀_mem.2 r ⟨hr.1, hrt⟩
    · have h0 : ‖y r‖ ≤ K := htmax ⟨le_of_not_ge hrt, hr.2⟩
      exact norm_eq_zero.mp (le_antisymm (h0.trans_eq hK0) (norm_nonneg _))
  linarith [le_csSup hS_bdd ht₁_mem]

private lemma mild_coupled_step_bd {p : Model} {n : ℕ} {d t₀ δ ρ K M : ℝ}
    {z₀ : X × X} {W : X × X → X} {u₁ v₁ u₂ v₂ y : ℝ → X} {tmax : ℝ}
    (hd : 0 ≤ d) (hK : 0 ≤ K) (hM : 0 ≤ M) (htmax : tmax ∈ Icc t₀ (t₀ + δ))
    (hW : ∀ a ∈ Metric.ball z₀ ρ, ∀ b ∈ Metric.ball z₀ ρ, ‖W a - W b‖ ≤ K * ‖a - b‖)
    (hsub : ∀ r ∈ Icc t₀ (t₀ + δ), (u₁ r, v₁ r) ∈ Metric.ball z₀ ρ ∧ (u₂ r, v₂ r) ∈ Metric.ball z₀ ρ)
    (hmax : ∀ r ∈ Icc t₀ (t₀ + δ), max ‖u₁ r - u₂ r‖ ‖v₁ r - v₂ r‖ ≤ M)
    (hy : mild p n d t₀ (Icc t₀ (t₀ + δ)) 0 (fun t => W (u₁ t, v₁ t) - W (u₂ t, v₂ t)) y) :
    ‖y tmax‖ ≤ (K * δ) * M := by
  obtain ⟨_, _, heq⟩ := hy.2.2 tmax htmax
  dsimp only at heq
  rw [heq, heat_zero_vec p (mul_nonneg hd (sub_nonneg.mpr htmax.1)), zero_add]
  have hnorm_pt : ∀ r ∈ Ioc t₀ tmax, ‖heat p (d * (tmax - r)) (W (u₁ r, v₁ r) - W (u₂ r, v₂ r))‖ ≤ K * M :=
    fun r hr => by
      have hrm : r ∈ Icc t₀ (t₀ + δ) := ⟨hr.1.le, hr.2.trans htmax.2⟩
      have hb := hsub r hrm
      calc ‖heat p (d * (tmax - r)) (W (u₁ r, v₁ r) - W (u₂ r, v₂ r))‖
          ≤ ‖W (u₁ r, v₁ r) - W (u₂ r, v₂ r)‖ := norm_heat_le p (mul_nonneg hd (sub_nonneg.mpr hr.2)) _
        _ ≤ K * ‖(u₁ r, v₁ r) - (u₂ r, v₂ r)‖ := hW _ hb.1 _ hb.2
        _ = K * max ‖u₁ r - u₂ r‖ ‖v₁ r - v₂ r‖ := by rw [Prod.mk_sub_mk, Prod.norm_def]
        _ ≤ K * M := mul_le_mul_of_nonneg_left (hmax r hrm) hK
  calc ‖∫ r in t₀..tmax, heat p (d * (tmax - r)) (W (u₁ r, v₁ r) - W (u₂ r, v₂ r))‖
      ≤ (K * M) * |tmax - t₀| := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => by
        rw [uIoc_of_le htmax.1] at hr; exact hnorm_pt r hr
    _ = (K * M) * (tmax - t₀) := by rw [abs_of_nonneg (sub_nonneg.mpr htmax.1)]
    _ ≤ (K * δ) * M := by nlinarith [htmax.2, mul_nonneg hK hM]

private lemma mild_coupled_sSup_mem {s T : ℝ} {u₁ v₁ u₂ v₂ : ℝ → X}
    (hsT : s ≤ T) (h0u : u₁ s = u₂ s) (h0v : v₁ s = v₂ s)
    (hc₁u : ContinuousOn u₁ (Icc s T)) (hc₁v : ContinuousOn v₁ (Icc s T))
    (hc₂u : ContinuousOn u₂ (Icc s T)) (hc₂v : ContinuousOn v₂ (Icc s T)) :
    let S : Set ℝ := {t ∈ Icc s T | ∀ r ∈ Icc s t, u₁ r = u₂ r ∧ v₁ r = v₂ r}
    s ∈ S ∧ BddAbove S ∧ sSup S ∈ S := by
  intro S
  have hs_mem : s ∈ S := ⟨⟨le_rfl, hsT⟩, fun r hr => by
    rw [le_antisymm hr.2 hr.1, h0u, h0v]; exact ⟨rfl, rfl⟩⟩
  have hS_ne : S.Nonempty := ⟨s, hs_mem⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ ht => ht.1.2⟩
  set t₀ := sSup S
  have ht₀_lo : s ≤ t₀ := le_csSup hS_bdd hs_mem
  have ht₀_hi : t₀ ≤ T := csSup_le hS_ne fun _ ht => ht.1.2
  refine ⟨hs_mem, hS_bdd, ⟨ht₀_lo, ht₀_hi⟩, fun r hr => ?_⟩
  by_cases hlt : r < t₀
  · obtain ⟨t, htS, hrt⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact htS.2 r ⟨hr.1, hrt.le⟩
  · rw [le_antisymm hr.2 (le_of_not_gt hlt)]
    by_cases hse : s = t₀
    · rw [← hse, h0u, h0v]; exact ⟨rfl, rfl⟩
    · have : (𝓝[Ico s t₀] t₀).NeBot := neBot_nhdsWithin_Ico (lt_of_le_of_ne ht₀_lo hse)
      have heq_ev : ∀ᶠ τ in 𝓝[Ico s t₀] t₀, u₁ τ = u₂ τ ∧ v₁ τ = v₂ τ :=
        eventually_of_mem self_mem_nhdsWithin fun τ (hτ : τ ∈ Ico s t₀) => by
          obtain ⟨t, htS, hτt⟩ := exists_lt_of_lt_csSup hS_ne hτ.2
          exact htS.2 τ ⟨hτ.1, hτt.le⟩
      have hsub : Ico s t₀ ⊆ Icc s T := fun τ (hτ : τ ∈ Ico s t₀) => ⟨hτ.1, hτ.2.le.trans ht₀_hi⟩
      exact ⟨tendsto_nhds_unique ((hc₁u t₀ ⟨ht₀_lo, ht₀_hi⟩).mono hsub).tendsto
          ((((hc₂u t₀ ⟨ht₀_lo, ht₀_hi⟩).mono hsub).tendsto).congr'
            (heq_ev.mono fun _ h => h.1.symm)),
        tendsto_nhds_unique ((hc₁v t₀ ⟨ht₀_lo, ht₀_hi⟩).mono hsub).tendsto
          ((((hc₂v t₀ ⟨ht₀_lo, ht₀_hi⟩).mono hsub).tendsto).congr'
            (heq_ev.mono fun _ h => h.2.symm))⟩

private lemma mild_coupled_extend {p : Model} {n : ℕ} {d₁ d₂ t₀ ρ K δ : ℝ}
    {z₀ : X × X} {Φ Ψ : X × X → X} {u₁ v₁ u₂ v₂ : ℝ → X}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hK : 0 ≤ K) (hδ_pos : 0 < δ) (hKδ : K * δ < 1)
    (hLip : ∀ a ∈ Metric.ball z₀ ρ, ∀ b ∈ Metric.ball z₀ ρ,
      ‖Φ a - Φ b‖ ≤ K * ‖a - b‖ ∧ ‖Ψ a - Ψ b‖ ≤ K * ‖a - b‖)
    (hsub : ∀ t ∈ Icc t₀ (t₀ + δ),
      (u₁ t, v₁ t) ∈ Metric.ball z₀ ρ ∧ (u₂ t, v₂ t) ∈ Metric.ball z₀ ρ)
    (hdu : mild p n d₁ t₀ (Icc t₀ (t₀ + δ)) 0 (fun t => Φ (u₁ t, v₁ t) - Φ (u₂ t, v₂ t)) (fun t => u₁ t - u₂ t))
    (hdv : mild p n d₂ t₀ (Icc t₀ (t₀ + δ)) 0 (fun t => Ψ (u₁ t, v₁ t) - Ψ (u₂ t, v₂ t)) (fun t => v₁ t - v₂ t)) :
    ∀ r ∈ Icc t₀ (t₀ + δ), u₁ r = u₂ r ∧ v₁ r = v₂ r := by
  have hdiff_c : ContinuousOn (fun t : ℝ => max ‖u₁ t - u₂ t‖ ‖v₁ t - v₂ t‖) (Icc t₀ (t₀ + δ)) :=
    fun t ht => (continuous_norm.continuousAt.comp_continuousWithinAt (hdu.2.1 t ht)).max
      (continuous_norm.continuousAt.comp_continuousWithinAt (hdv.2.1 t ht))
  obtain ⟨tmax, htmax_mem, htmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith : t₀ ≤ t₀ + δ)) hdiff_c
  set M := max ‖u₁ tmax - u₂ tmax‖ ‖v₁ tmax - v₂ tmax‖
  have hM_nn : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  have hM_max : ∀ r ∈ Icc t₀ (t₀ + δ), max ‖u₁ r - u₂ r‖ ‖v₁ r - v₂ r‖ ≤ M := fun r hr => htmax hr
  have hM_u : ‖u₁ tmax - u₂ tmax‖ ≤ (K * δ) * M :=
    mild_coupled_step_bd (W := Φ) (M := M) (y := fun t => u₁ t - u₂ t)
      hd₁ hK hM_nn htmax_mem (fun a ha b hb => (hLip a ha b hb).1) hsub hM_max hdu
  have hM_v : ‖v₁ tmax - v₂ tmax‖ ≤ (K * δ) * M :=
    mild_coupled_step_bd (W := Ψ) (M := M) (y := fun t => v₁ t - v₂ t)
      hd₂ hK hM_nn htmax_mem (fun a ha b hb => (hLip a ha b hb).2) hsub hM_max hdv
  have hM_le : M ≤ (K * δ) * M := max_le hM_u hM_v
  have hM0 : M = 0 := by
    by_contra hne
    have hpos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hne)
    exact not_lt_of_ge hM_le (by simpa [one_mul] using mul_lt_mul_of_pos_right hKδ hpos)
  intro r hr
  have hd0 : max ‖u₁ r - u₂ r‖ ‖v₁ r - v₂ r‖ ≤ 0 := (hM_max r hr).trans_eq hM0
  have h1 : ‖u₁ r - u₂ r‖ = 0 := le_antisymm ((le_max_left _ _).trans hd0) (norm_nonneg _)
  have h2 : ‖v₁ r - v₂ r‖ = 0 := le_antisymm ((le_max_right _ _).trans hd0) (norm_nonneg _)
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp h1), sub_eq_zero.mp (norm_eq_zero.mp h2)⟩

theorem mild_unique_coupled {p : Model} {n : ℕ} {d₁ d₂ s T : ℝ}
    {U : Set (X × X)} {Φ Ψ : X × X → X} {u₀ v₀ : X} {u₁ v₁ u₂ v₂ : ℝ → X}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hsT : s ≤ T)
    (hloc : ∀ z ∈ U, ∃ ρ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ a ∈ Metric.ball z ρ, ∀ b ∈ Metric.ball z ρ,
        ‖Φ a - Φ b‖ ≤ K * ‖a - b‖ ∧ ‖Ψ a - Ψ b‖ ≤ K * ‖a - b‖)
    (h₁_in : ∀ t ∈ Icc s T, (u₁ t, v₁ t) ∈ U)
    (_h₂_in : ∀ t ∈ Icc s T, (u₂ t, v₂ t) ∈ U)
    (hu₁ : mild p n d₁ s (Icc s T) u₀ (fun t => Φ (u₁ t, v₁ t)) u₁)
    (hv₁ : mild p n d₂ s (Icc s T) v₀ (fun t => Ψ (u₁ t, v₁ t)) v₁)
    (hu₂ : mild p n d₁ s (Icc s T) u₀ (fun t => Φ (u₂ t, v₂ t)) u₂)
    (hv₂ : mild p n d₂ s (Icc s T) v₀ (fun t => Ψ (u₂ t, v₂ t)) v₂) :
    ∀ t ∈ Icc s T, u₁ t = u₂ t ∧ v₁ t = v₂ t := by
  have hres := mild_coupled_sSup_mem hsT (hu₁.1.trans hu₂.1.symm)
    (hv₁.1.trans hv₂.1.symm) hu₁.2.1 hv₁.2.1 hu₂.2.1 hv₂.2.1
  let S : Set ℝ := {t ∈ Icc s T | ∀ r ∈ Icc s t, u₁ r = u₂ r ∧ v₁ r = v₂ r}
  have hS_bdd : BddAbove S := hres.2.1
  have ht₀_mem : sSup S ∈ S := hres.2.2
  have ht₀_lo : s ≤ sSup S := ht₀_mem.1.1
  have ht₀_hi : sSup S ≤ T := ht₀_mem.1.2
  set t₀ := sSup S
  suffices hT : t₀ = T by rw [← hT]; exact ht₀_mem.2
  by_contra hne
  have hlt : t₀ < T := lt_of_le_of_ne ht₀_hi hne
  obtain ⟨ρ, hρ, K, hK, hLip⟩ := hloc (u₁ t₀, v₁ t₀) (h₁_in t₀ ⟨ht₀_lo, ht₀_hi⟩)
  have hpair_eq := ht₀_mem.2 t₀ ⟨ht₀_lo, le_rfl⟩
  have hball₁ : ∀ᶠ t in 𝓝[Icc s T] t₀, (u₁ t, v₁ t) ∈ Metric.ball (u₁ t₀, v₁ t₀) ρ :=
    ((hu₁.2.1.prodMk hv₁.2.1) t₀ ⟨ht₀_lo, ht₀_hi⟩).tendsto.eventually (Metric.ball_mem_nhds _ hρ)
  have hball₂ : ∀ᶠ t in 𝓝[Icc s T] t₀, (u₂ t, v₂ t) ∈ Metric.ball (u₁ t₀, v₁ t₀) ρ := by
    have ht := ((hu₂.2.1.prodMk hv₂.2.1) t₀ ⟨ht₀_lo, ht₀_hi⟩).tendsto
    rw [show (u₂ t₀, v₂ t₀) = (u₁ t₀, v₁ t₀) from Prod.ext hpair_eq.1.symm hpair_eq.2.symm] at ht
    exact ht.eventually (Metric.ball_mem_nhds _ hρ)
  obtain ⟨δ₀, hδ₀, hball_sub⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem hball₁ hball₂)
  set δ := min (min (T - t₀) (δ₀ / 2)) (1 / (2 * (K + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min (sub_pos.mpr hlt) (half_pos hδ₀)) (by positivity)
  have ht₁_hi : t₀ + δ ≤ T := by
    have h1 : δ ≤ min (T - t₀) (δ₀ / 2) := min_le_left _ _
    have h2 : min (T - t₀) (δ₀ / 2) ≤ T - t₀ := min_le_left _ _
    linarith
  have hsub_ball : ∀ t ∈ Icc t₀ (t₀ + δ),
      (u₁ t, v₁ t) ∈ Metric.ball (u₁ t₀, v₁ t₀) ρ ∧ (u₂ t, v₂ t) ∈ Metric.ball (u₁ t₀, v₁ t₀) ρ :=
    fun t ht => hball_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hδd : δ ≤ δ₀ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨ht₀_lo.trans ht.1, ht.2.trans ht₁_hi⟩⟩
  have hru₁ := mild_mono (mild_restrict_right hd₁ ht₀_lo ht₀_hi hu₁) (Icc_subset_Icc_right ht₁_hi)
  have hru₂ := mild_restrict_right hd₁ ht₀_lo ht₀_hi hu₂
  rw [← hpair_eq.1] at hru₂
  have hdu := mild_sub hd₁ (fun _ (ht : _ ∈ Icc t₀ (t₀ + δ)) => ht.1) hru₁
    (mild_mono hru₂ (Icc_subset_Icc_right ht₁_hi))
  have hrv₁ := mild_mono (mild_restrict_right hd₂ ht₀_lo ht₀_hi hv₁) (Icc_subset_Icc_right ht₁_hi)
  have hrv₂ := mild_restrict_right hd₂ ht₀_lo ht₀_hi hv₂
  rw [← hpair_eq.2] at hrv₂
  have hdv := mild_sub hd₂ (fun _ (ht : _ ∈ Icc t₀ (t₀ + δ)) => ht.1) hrv₁
    (mild_mono hrv₂ (Icc_subset_Icc_right ht₁_hi))
  have hKδ_lt : K * δ < 1 := by
    have hδ2 : δ ≤ 1 / (2 * (K + 1)) := min_le_right _ _
    have hmul : (K + 1) * (1 / (2 * (K + 1))) = 1 / 2 := by field_simp
    nlinarith
  have hext := mild_coupled_extend hd₁ hd₂ hK hδ_pos hKδ_lt hLip hsub_ball hdu hdv
  have ht₁_mem : t₀ + δ ∈ S := ⟨⟨by linarith, ht₁_hi⟩, fun r hr => by
    by_cases hrt : r ≤ t₀
    · exact ht₀_mem.2 r ⟨hr.1, hrt⟩
    · exact hext r ⟨le_of_not_ge hrt, hr.2⟩⟩
  linarith [le_csSup hS_bdd ht₁_mem]

theorem mild_unique_locallyLipschitz {p : Model} {n : ℕ} {d s T : ℝ}
    {U : Set X} {Φ : X → X} {u₀ : X} {u₁ u₂ : ℝ → X}
    (hd : 0 ≤ d) (hsT : s ≤ T)
    (hloc : ∀ z ∈ U, ∃ ρ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ a ∈ Metric.ball z ρ, ∀ b ∈ Metric.ball z ρ, ‖Φ a - Φ b‖ ≤ K * ‖a - b‖)
    (h₁_in : ∀ t ∈ Icc s T, u₁ t ∈ U)
    (h₂_in : ∀ t ∈ Icc s T, u₂ t ∈ U)
    (hu₁ : mild p n d s (Icc s T) u₀ (fun t => Φ (u₁ t)) u₁)
    (hu₂ : mild p n d s (Icc s T) u₀ (fun t => Φ (u₂ t)) u₂) :
    ∀ t ∈ Icc s T, u₁ t = u₂ t := by
  have hz : mild p n 0 s (Icc s T) 0 (fun _ => (0 : X)) (fun _ => (0 : X)) :=
    ⟨rfl, continuousOn_const, fun t _ => ⟨proj_zero_eq_zero n,
      by simp [heat_zero_vec p le_rfl], by simp [heat_zero_vec p le_rfl]⟩⟩
  have h := mild_unique_coupled (U := U ×ˢ univ) (Φ := fun q => Φ q.1) (Ψ := fun _ => 0)
    hd le_rfl hsT
    (fun z hz => by
      obtain ⟨ρ, hρ, K, hK, hL⟩ := hloc z.1 hz.1
      refine ⟨ρ, hρ, K, hK, fun a ha b hb => ⟨?_, by simp; positivity⟩⟩
      exact (hL a.1 (by simpa [Metric.mem_ball, Prod.dist_eq] using lt_of_le_of_lt (le_max_left _ _) ha)
        b.1 (by simpa [Metric.mem_ball, Prod.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hb)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hK))
    (fun t ht => ⟨h₁_in t ht, trivial⟩) (fun t ht => ⟨h₂_in t ht, trivial⟩)
    hu₁ hz hu₂ hz
  exact fun t ht => (h t ht).1

/-! ### Headline standalone uniqueness theorems for valid `Run`s (any rank `n : ℕ`, including PDE `n = 0`) -/

theorem run_unique_common_T {p : Model} (hL : 0 < p.L) {n : ℕ} {e T₁ T₂ : ℝ}
    {u₀ v₀ : X} {u₁ v₁ u₂ v₂ : ℝ → X}
    (he : 0 < e) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hs₁ : ∀ t ∈ Icc 0 T₁, safe p e (u₁ t) (v₁ t))
    (hs₂ : ∀ t ∈ Icc 0 T₂, safe p e (u₂ t) (v₂ t))
    (hu₁ : mild p n 1 0 (Icc 0 T₁) u₀ (fun t => F p n e (u₁ t) (v₁ t)) u₁)
    (hv₁ : mild p n e 0 (Icc 0 T₁) v₀ (fun t => e • G p n e (u₁ t) (v₁ t)) v₁)
    (hu₂ : mild p n 1 0 (Icc 0 T₂) u₀ (fun t => F p n e (u₂ t) (v₂ t)) u₂)
    (hv₂ : mild p n e 0 (Icc 0 T₂) v₀ (fun t => e • G p n e (u₂ t) (v₂ t)) v₂) :
    ∀ t ∈ Icc 0 (min T₁ T₂), u₁ t = u₂ t ∧ v₁ t = v₂ t := by
  let U : Set (X × X) := {q | ∀ x ∈ domK p,
    ContDiffAt ℝ 2 p.H (value p q.1 x, value p q.2 x, e) ∧
    ContDiffAt ℝ 2 p.g (value p q.1 x, value p q.2 x, e)}
  refine mild_unique_coupled zero_le_one he.le (le_min hT₁ hT₂) (U := U)
    (Φ := fun q => F p n e q.1 q.2) (Ψ := fun q => e • G p n e q.1 q.2) ?_ ?_ ?_
    (mild_mono hu₁ (Icc_subset_Icc_right (min_le_left _ _)))
    (mild_mono hv₁ (Icc_subset_Icc_right (min_le_left _ _)))
    (mild_mono hu₂ (Icc_subset_Icc_right (min_le_right _ _)))
    (mild_mono hv₂ (Icc_subset_Icc_right (min_le_right _ _)))
  · intro q hq
    obtain ⟨KF, UF, hUF, hLF⟩ := F_locallyLipschitz_of_safe2 hL n fun x hx => (hq x hx).1
    obtain ⟨KG, UG, hUG, hLG⟩ := G_locallyLipschitz_of_safe2 hL n fun x hx => (hq x hx).2
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hUF hUG)
    refine ⟨ρ, hρ, max (KF : ℝ) (e * (KG : ℝ)), by positivity, fun a ha b hb => ⟨?_, ?_⟩⟩
    · have h := hLF.dist_le_mul a (hsub ha).1 b (hsub hb).1
      rw [dist_eq_norm, dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · have h := hLG.dist_le_mul a (hsub ha).2 b (hsub hb).2
      rw [dist_eq_norm, dist_eq_norm] at h
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg he.le]
      calc e * ‖G p n e a.1 a.2 - G p n e b.1 b.2‖
          ≤ e * ((KG : ℝ) * ‖a - b‖) := mul_le_mul_of_nonneg_left h he.le
        _ = (e * (KG : ℝ)) * ‖a - b‖ := by ring
        _ ≤ max (KF : ℝ) (e * (KG : ℝ)) * ‖a - b‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · intro t ht x hx
    exact ⟨((hs₁ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).1 x hx).1.of_le (by simp),
      ((hs₁ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).1 x hx).2.of_le (by simp)⟩
  · intro t ht x hx
    exact ⟨((hs₂ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).1 x hx).1.of_le (by simp),
      ((hs₂ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).1 x hx).2.of_le (by simp)⟩

theorem run_unique_common_interval {p : Model} (hL : 0 < p.L) {B : Box} {n : ℕ}
    {e : ℝ} {x : Input} {z₁ z₂ : Run} (he : 0 < e)
    (h₁ : first p B n e x z₁) (h₂ : first p B n e x z₂) :
    ∀ t ∈ Icc 0 (min z₁.t z₂.t), z₁.u t = z₂.u t ∧ z₁.v t = z₂.v t := by
  obtain ⟨ht1, _, _, T₁, hT₁, hs₁, hu₁, hv₁⟩ := h₁
  obtain ⟨ht2, _, _, T₂, hT₂, hs₂, hu₂, hv₂⟩ := h₂
  have h := run_unique_common_T hL he (ht1.trans hT₁).le (ht2.trans hT₂).le hs₁ hs₂ hu₁ hv₁ hu₂ hv₂
  exact fun t ht => h t ⟨ht.1, ht.2.trans (min_le_min hT₁.le hT₂.le)⟩

theorem run_unique_hit_time {p : Model} (hL : 0 < p.L) {B : Box} {n : ℕ}
    {e : ℝ} {x : Input} {z₁ z₂ : Run} (he : 0 < e)
    (h₁ : first p B n e x z₁) (h₂ : first p B n e x z₂) :
    z₁.t = z₂.t := by
  have heq := run_unique_common_interval hL he h₁ h₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := (heq z₁.t ⟨h₁.1.le, le_min le_rfl hlt.le⟩).1
    have hsep := h₂.2.2.1 z₁.t ⟨h₁.1.le, hlt⟩
    rw [← h, h₁.2.1] at hsep; exact lt_irrefl _ hsep
  · have h := (heq z₂.t ⟨h₂.1.le, le_min hgt.le le_rfl⟩).1
    have hsep := h₁.2.2.1 z₂.t ⟨h₂.1.le, hgt⟩
    rw [h, h₂.2.1] at hsep; exact lt_irrefl _ hsep

theorem run_unique_exit {p : Model} (hL : 0 < p.L) {B : Box} {n : ℕ}
    {e : ℝ} {x : Input} {z₁ z₂ : Run} (he : 0 < e)
    (h₁ : first p B n e x z₁) (h₂ : first p B n e x z₂) :
    z₁.exit e = z₂.exit e := by
  have ht := run_unique_hit_time hL he h₁ h₂
  have h := run_unique_common_interval hL he h₁ h₂ z₁.t ⟨h₁.1.le, by simp [ht]⟩
  unfold Run.exit
  rw [← ht, h.1, h.2]

/-! ### Uniqueness for reduced, frozen, inner, pole, quadrature, outgoing, and third-order problems -/

private lemma contDiffAt_slow_of_onLower {p : Model} (hL : 0 < p.L) {n : ℕ} {g : Chart} {B : Box}
    (hc : chartOK p n g B) {v : X} (ho : onLower p n g v) (hp : 0 < g.height v) :
    ContDiffAt ℝ 1 (slow p n g) v := by
  have hlow_cd : ContDiffAt ℝ 2 g.low v := (ho.2.2.2.2.2.2 hp).2.1
  have hinv := (hc.2.2.2.2.2.2 v ho.1 (g.low v) ho.2.1).1
  have hU_cd : ContDiffAt ℝ 5 (fun y : ℝ × X => g.U y.1 y.2) (g.low v, v) := hinv.2.2.2.2.1
  have hlo_cd : ContDiffAt ℝ 2 g.lower v :=
    ContDiffAt.comp (f := fun x : X => (g.low x, x)) v
      (hU_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 5)) (hlow_cd.prodMk contDiffAt_id)
  have hG_cd : ContDiffAt ℝ 1 (fun q : ℝ × X × X => G p n q.1 q.2.1 q.2.2) (0, g.lower v, v) :=
    (contDiffAt_G hL n hinv.2.2.2.1).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  exact ContDiffAt.comp (f := fun x : X => ((0 : ℝ), g.lower x, x)) v hG_cd
    ((contDiffAt_const (c := (0 : ℝ))).prodMk
      ((hlo_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).prodMk contDiffAt_id))

theorem reduced_unique {p : Model} (hL : 0 < p.L) {n : ℕ} {g : Chart} {B : Box}
    {r₁ r₂ : Contact} {w : X} (hc : chartOK p n g B)
    (h₁ : reduced p n g r₁ w) (h₂ : reduced p n g r₂ w) :
    r₁.T = r₂.T ∧ (∀ t ∈ Icc 0 r₁.T, r₁.path t = r₂.path t) ∧ r₁.V = r₂.V := by
  let U : Set X := {v | ContDiffAt ℝ 1 (slow p n g) v}
  have heq_lt : ∀ τ ∈ Ico 0 (min r₁.T r₂.T), ∀ t ∈ Icc 0 τ, r₁.path t = r₂.path t := fun τ hτ =>
    mild_unique_locallyLipschitz zero_le_one hτ.1 (U := U) (Φ := slow p n g)
      (fun z hz => by
        obtain ⟨K, V, hV, hLip⟩ := (hz : ContDiffAt ℝ 1 (slow p n g) z).exists_lipschitzOnWith
        obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp hV
        exact ⟨ρ, hρ, K, K.coe_nonneg, fun a ha b hb => by
          simpa [dist_eq_norm] using hLip.dist_le_mul a (hsub ha) b (hsub hb)⟩)
      (fun t ht => contDiffAt_slow_of_onLower hL hc
        (h₁.2.2.1 t ⟨ht.1, ht.2.trans (hτ.2.le.trans (min_le_left _ _))⟩)
        (h₁.2.2.2.2.1 t ⟨ht.1, lt_of_le_of_lt ht.2 (lt_of_lt_of_le hτ.2 (min_le_left _ _))⟩))
      (fun t ht => contDiffAt_slow_of_onLower hL hc
        (h₂.2.2.1 t ⟨ht.1, ht.2.trans (hτ.2.le.trans (min_le_right _ _))⟩)
        (h₂.2.2.2.2.1 t ⟨ht.1, lt_of_le_of_lt ht.2 (lt_of_lt_of_le hτ.2 (min_le_right _ _))⟩))
      (mild_mono h₁.2.1 (Icc_subset_Icc_right (hτ.2.le.trans (min_le_left _ _))))
      (mild_mono h₂.2.1 (Icc_subset_Icc_right (hτ.2.le.trans (min_le_right _ _))))
  have hm_pos : 0 < min r₁.T r₂.T := lt_min h₁.1 h₂.1
  have heq_Icc : ∀ t ∈ Icc 0 (min r₁.T r₂.T), r₁.path t = r₂.path t := fun t ht => by
    by_cases hlt : t < min r₁.T r₂.T
    · exact heq_lt t ⟨ht.1, hlt⟩ t ⟨ht.1, le_rfl⟩
    · have hteq : t = min r₁.T r₂.T := le_antisymm ht.2 (le_of_not_gt hlt); subst hteq
      have hne_nhds : (𝓝[Ico 0 (min r₁.T r₂.T)] (min r₁.T r₂.T)).NeBot := neBot_nhdsWithin_Ico hm_pos
      have hev : ∀ᶠ τ in 𝓝[Ico 0 (min r₁.T r₂.T)] (min r₁.T r₂.T), r₁.path τ = r₂.path τ :=
        eventually_of_mem self_mem_nhdsWithin fun τ (hτ : τ ∈ Ico 0 (min r₁.T r₂.T)) =>
          heq_lt τ hτ τ ⟨hτ.1, le_rfl⟩
      have hsub1 : Ico 0 (min r₁.T r₂.T) ⊆ Icc 0 r₁.T :=
        fun τ (hτ : τ ∈ Ico 0 (min r₁.T r₂.T)) => ⟨hτ.1, hτ.2.le.trans (min_le_left _ _)⟩
      have hsub2 : Ico 0 (min r₁.T r₂.T) ⊆ Icc 0 r₂.T :=
        fun τ (hτ : τ ∈ Ico 0 (min r₁.T r₂.T)) => ⟨hτ.1, hτ.2.le.trans (min_le_right _ _)⟩
      exact tendsto_nhds_unique
        ((h₁.2.1.2.1 _ ⟨hm_pos.le, min_le_left _ _⟩).mono hsub1).tendsto
        (((h₂.2.1.2.1 _ ⟨hm_pos.le, min_le_right _ _⟩).mono hsub2).tendsto.congr'
          (hev.mono fun _ h => h.symm))
  have hT_eq : r₁.T = r₂.T := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := heq_Icc r₁.T ⟨h₁.1.le, le_min le_rfl hlt.le⟩
      have hp := h₂.2.2.2.2.1 r₁.T ⟨h₁.1.le, hlt⟩
      rw [← h] at hp; exact lt_irrefl _ (hp.trans_eq h₁.2.2.2.2.2.1)
    · have h := heq_Icc r₂.T ⟨h₂.1.le, le_min hgt.le le_rfl⟩
      have hp := h₁.2.2.2.2.1 r₂.T ⟨h₂.1.le, hgt⟩
      rw [h] at hp; exact lt_irrefl _ (hp.trans_eq h₂.2.2.2.2.2.1)
  have heq_path : ∀ t ∈ Icc 0 r₁.T, r₁.path t = r₂.path t := fun t ht =>
    heq_Icc t ⟨ht.1, le_min ht.2 (hT_eq ▸ ht.2)⟩
  have hV_eq : r₁.V = r₂.V := by
    have hmem : Icc 0 r₁.T ∈ 𝓝[Iic r₁.T] r₁.T :=
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, h₁.1, fun t ht => ⟨ht.1.le, ht.2⟩⟩
    have h1d : HasDerivWithinAt r₁.path r₁.V (Iic r₁.T) r₁.T := h₁.2.2.2.2.2.2.2
    have h2d : HasDerivWithinAt r₁.path r₂.V (Iic r₁.T) r₁.T :=
      (hT_eq ▸ h₂.2.2.2.2.2.2.2).congr_of_eventuallyEq
        (eventually_of_mem hmem fun t ht => heq_path t ht) (heq_path r₁.T ⟨h₁.1.le, le_rfl⟩)
    exact (h1d.derivWithin (uniqueDiffWithinAt_Iic r₁.T)).symm.trans
      (h2d.derivWithin (uniqueDiffWithinAt_Iic r₁.T))
  exact ⟨hT_eq, heq_path, hV_eq⟩

theorem frozen_unique {p : Model} (hL : 0 < p.L) {n : ℕ} {g : Chart}
    {u w : X} {z₁ z₂ : ℝ → X}
    (h₁ : frozen p n g u w z₁) (h₂ : frozen p n g u w z₂) :
    ∀ t ≥ 0, z₁ t = z₂ t := by
  intro t ht
  let U : Set X := {y | ∀ x ∈ domK p, ContDiffAt ℝ 2 p.H (value p y x, value p (proj n w) x, 0)}
  refine mild_unique_locallyLipschitz zero_le_one ht (U := U)
    (Φ := fun y => F p n 0 y (proj n w)) ?_
    (fun r hr x hx => ((h₁.2.1 r hr.1).1 x hx).1.of_le (by simp))
    (fun r hr x hx => ((h₂.2.1 r hr.1).1 x hx).1.of_le (by simp))
    (mild_mono h₁.1 (fun _ hr => hr.1))
    (mild_mono h₂.1 (fun _ hr => hr.1)) t ⟨ht, le_rfl⟩
  intro y hy
  obtain ⟨K, V, hV, hLip⟩ := F_locallyLipschitz_of_safe2 hL n hy
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp (continuous_id.prodMk continuous_const |>.continuousAt.preimage_mem_nhds hV)
  exact ⟨ρ, hρ, K, K.coe_nonneg, fun a ha b hb => by
    have h := hLip.dist_le_mul (a, proj n w) (hsub ha) (b, proj n w) (hsub hb)
    simpa [dist_eq_norm, Prod.dist_eq] using h⟩

private lemma lap_symm {p : Model} {y₁ d₁ y₂ d₂ : X} (h1 : lap p y₁ d₁) (h2 : lap p y₂ d₂) :
    ∑' j : ℕ, coef p d₁ j * coef p y₂ j = ∑' j : ℕ, coef p y₁ j * coef p d₂ j :=
  tsum_congr fun j => by unfold coef; rw [h1 j, h2 j]; ring

theorem innerSource_unique {p : Model} (hL : 0 < p.L) {n : ℕ} {g : Chart} {r : Contact}
    {B : Box} {c : ℝ} {χ₁ χ₂ : ℝ} (hs : simple p n g r B c)
    (hsafe : safe p 0 (resting g r) r.v)
    (h₁ : innerSource p n g r χ₁) (h₂ : innerSource p n g r χ₂) :
    χ₁ = χ₂ := by
  obtain ⟨y₁, hp1, ha1, hl1, hc1⟩ := h₁
  obtain ⟨y₂, hp2, ha2, hl2, hc2⟩ := h₂
  let DF := fderiv ℝ (fun b => F p n 0 b r.v) (resting g r)
  let y := y₁ - y₂
  have hp : proj n y = y := by rw [← projCLM_eq_proj, map_sub, projCLM_eq_proj, projCLM_eq_proj, hp1, hp2]
  have ha : avg y = 0 := by
    change y₁ 0 - y₂ 0 = 0
    rw [show y₁ 0 = 0 from ha1, show y₂ 0 = 0 from ha2, sub_self]
  have hl : lap p y (avg (DF y) • phi g r - DF y) := fun j => by
    have hsub := congrArg₂ (· - ·) (hl1 j) (hl2 j)
    have hlin : stable p n g r (critical g r) y₁ - stable p n g r (critical g r) y₂ =
        DF y - avg (DF y) • phi g r := by
      unfold stable transverse
      change (DF y₁ - avg (DF y₁) • phi g r) - (DF y₂ - avg (DF y₂) • phi g r) =
        DF (y₁ - y₂) - avg (DF (y₁ - y₂)) • phi g r
      rw [map_sub]
      have havg_s : avg (DF y₁) - avg (DF y₂) = avg (DF y₁ - DF y₂) := rfl
      rw [← havg_s, sub_smul]; abel
    have hlhs : (avg (DF y) • phi g r - DF y) j =
        (-drift p n g r (critical g r) - stable p n g r (critical g r) y₁) j -
        (-drift p n g r (critical g r) - stable p n g r (critical g r) y₂) j := by
      have : avg (DF y) • phi g r - DF y =
          (-drift p n g r (critical g r) - stable p n g r (critical g r) y₁) -
          (-drift p n g r (critical g r) - stable p n g r (critical g r) y₂) := by
        calc avg (DF y) • phi g r - DF y = -(DF y - avg (DF y) • phi g r) := by abel
          _ = -(stable p n g r (critical g r) y₁ - stable p n g r (critical g r) y₂) := by rw [← hlin]
          _ = _ := by abel
      rw [this]; rfl
    rw [hlhs, hsub]
    change -μ p j * y₁ j - -μ p j * y₂ j = -μ p j * (y₁ j - y₂ j)
    ring
  have hphi_eig := hs.2.2.2.2.2.2.1
  have hphi_lap : lap p (phi g r) (-DF (phi g r)) := fun j => by
    simpa [zero_smul, zero_sub] using hphi_eig.2 j
  have hsum_eq : ∑' j : ℕ, coef p (avg (DF y) • phi g r - DF y) j * coef p (phi g r) j =
      ∑' j : ℕ, coef p y j * coef p (-DF (phi g r)) j := lap_symm hl hphi_lap
  have hsym := fderiv_F_u_selfAdjoint hL n hsafe hp hphi_eig.1
  have hcs : ∀ a b : X, Summable fun j : ℕ => coef p a j * coef p b j := fun a b =>
    (summable_sq a |>.add (summable_sq b)).of_norm_bounded fun j => by
      rw [Real.norm_eq_abs, abs_mul]
      have hle : ∀ z : X, |coef p z j| ≤ |z j| := fun z => by
        unfold coef; rw [abs_div, abs_of_pos (Real.sqrt_pos_of_pos (q_pos p j))]
        exact div_le_self (abs_nonneg _) (by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (q_ge_one p j))
      have := mul_le_mul (hle a) (hle b) (abs_nonneg _) (abs_nonneg _)
      nlinarith [sq_abs (a j), sq_abs (b j), sq_nonneg (|a j| - |b j|)]
  have hL_split : ∑' j : ℕ, coef p (avg (DF y) • phi g r - DF y) j * coef p (phi g r) j =
      avg (DF y) * (∑' j : ℕ, (coef p (phi g r) j) ^ 2) -
      ∑' j : ℕ, coef p (DF y) j * coef p (phi g r) j := by
    have h1 : Summable fun j : ℕ => avg (DF y) * (coef p (phi g r) j) ^ 2 :=
      ((hcs (phi g r) (phi g r)).congr fun j => by rw [sq]).mul_left (avg (DF y))
    have h2 := hcs (DF y) (phi g r)
    rw [← tsum_mul_left, ← h1.tsum_sub h2]
    refine tsum_congr fun j => ?_
    change ((avg (DF y) * (phi g r j) - DF y j) / Real.sqrt (q p j)) * coef p (phi g r) j = _
    unfold coef; ring
  have hR_neg : ∑' j : ℕ, coef p y j * coef p (-DF (phi g r)) j =
      -(∑' j : ℕ, coef p y j * coef p (DF (phi g r)) j) := by
    rw [← tsum_neg]; exact tsum_congr fun j => by
      change coef p y j * (-(DF (phi g r) j) / Real.sqrt (q p j)) = _; unfold coef; ring
  rw [hL_split, hR_neg] at hsum_eq
  have hmul0 : avg (DF y) * (∑' j : ℕ, (coef p (phi g r) j) ^ 2) = 0 := by linarith [hsym]
  have hphi_pos : 0 < ∑' j : ℕ, (coef p (phi g r) j) ^ 2 := by
    have h0 : (coef p (phi g r) 0) ^ 2 = 1 := by
      unfold coef; rw [q_zero, Real.sqrt_one, div_one]; rw [show phi g r 0 = 1 from hs.2.2.2.2.2.1]; norm_num
    have hs0 : Summable fun j : ℕ => (coef p (phi g r) j) ^ 2 :=
      (summable_sq _).of_nonneg_of_le (fun _ => sq_nonneg _) fun j => by
        unfold coef; rw [div_pow, Real.sq_sqrt (q_pos p j).le]; exact div_le_self (sq_nonneg _) (q_ge_one p j)
    linarith [hs0.le_tsum 0 fun _ _ => sq_nonneg _]
  have hDF0 : avg (DF y) = 0 := (mul_eq_zero.mp hmul0).resolve_right hphi_pos.ne'
  rw [hc1, hc2]
  have hdiff : avg (DF y₁ + F₁ p n (resting g r) r.v) - avg (DF y₂ + F₁ p n (resting g r) r.v) =
      avg (DF y) := by
    have hsub : DF y = DF y₁ - DF y₂ := map_sub DF y₁ y₂
    change (DF y₁ 0 + F₁ p n (resting g r) r.v 0) - (DF y₂ 0 + F₁ p n (resting g r) r.v 0) = DF y 0
    rw [hsub]; change _ = DF y₁ 0 - DF y₂ 0; ring
  linarith

theorem innerSource_unique_of_chartOK {p : Model} (hL : 0 < p.L) {n : ℕ} {g : Chart} {r : Contact}
    {B : Box} {c : ℝ} {w : X} {χ₁ χ₂ : ℝ} (hc : chartOK p n g B)
    (hr : reduced p n g r w) (hs : simple p n g r B c)
    (h₁ : innerSource p n g r χ₁) (h₂ : innerSource p n g r χ₂) :
    χ₁ = χ₂ := by
  have ho := hr.2.2.1 r.T ⟨hr.1.le, le_rfl⟩
  have ha_eq : g.low r.v = critical g r := ho.2.2.2.2.2.1 hr.2.2.2.2.2.1
  have hsafe := (hc.2.2.2.2.2.2 r.v ho.1 (critical g r) (ha_eq ▸ ho.2.1)).1.2.2.2.1
  exact innerSource_unique hL hs hsafe h₁ h₂

theorem polePart_unique {p : Model} (hL : 0 < p.L) {n : ℕ} {g : Chart} {r : Contact}
    {B : Box} {c : ℝ} {A : Airy} {pStar : X} {C₁ C₂ : ℝ}
    (hs : simple p n g r B c) (hsafe : safe p 0 (resting g r) r.v)
    (h₁ : polePart p n g r A pStar C₁) (h₂ : polePart p n g r A pStar C₂) :
    C₁ = C₂ := by
  obtain ⟨χ₁, hi₁, _, _, _, ht₁⟩ := h₁
  obtain ⟨χ₂, hi₂, _, _, _, ht₂⟩ := h₂
  have hχ : χ₁ = χ₂ := innerSource_unique hL hs hsafe hi₁ hi₂
  subst hχ
  exact FoldExit.AiryPole.polePart_unique_of_χ ht₁ ht₂

theorem quadratures_unique {p : Model} {n : ℕ} {g : Chart} {r : Contact}
    {B : Box} {A : Airy} {pStar : X} {C T₁ T₂ : ℝ} {v₁ v₂ : X}
    (h₁ : quadratures p n g r B A pStar C T₁ v₁)
    (h₂ : quadratures p n g r B A pStar C T₂ v₂) :
    T₁ = T₂ ∧ v₁ = v₂ := by
  have hT : T₁ = T₂ := by rw [h₁.2.2.1, h₂.2.2.1]
  exact ⟨hT, by rw [h₁.2.2.2, h₂.2.2.2, hT]⟩

private lemma ode_backwards_unique {a b : ℝ} {f : ℝ → ℝ} {o₁ o₂ : ℝ → ℝ}
    (hLip : ∃ K ≥ (0 : ℝ), ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ K * |x - y|)
    (h₀ : o₁ 0 = o₂ 0)
    (h₁ : ∀ t ≤ 0, o₁ t ∈ Icc a b ∧ HasDerivWithinAt o₁ (f (o₁ t)) (Iic 0) t)
    (h₂ : ∀ t ≤ 0, o₂ t ∈ Icc a b ∧ HasDerivWithinAt o₂ (f (o₂ t)) (Iic 0) t) :
    ∀ t ≤ 0, o₁ t = o₂ t := by
  obtain ⟨K, hK, hLf⟩ := hLip
  intro t ht
  set T := -t
  have hT : 0 ≤ T := by linarith
  let φ : ℝ → ℝ := fun τ => o₁ (-τ) - o₂ (-τ)
  have hφ_d : ∀ τ ∈ Icc 0 T, HasDerivWithinAt φ (-(f (o₁ (-τ)) - f (o₂ (-τ)))) (Icc 0 T) τ :=
    fun τ hτ => by
      have hneg : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Icc 0 T) τ :=
        (hasDerivAt_neg τ).hasDerivWithinAt
      have hmaps : MapsTo (fun s : ℝ => -s) (Icc 0 T) (Iic 0) := fun s hs => by
        show -s ≤ 0; linarith [hs.1]
      have d1 := ((h₁ (-τ) (by linarith [hτ.1])).2.comp τ hneg hmaps).congr_deriv
        (show f (o₁ (-τ)) * (-1) = -f (o₁ (-τ)) by ring)
      have d2 := ((h₂ (-τ) (by linarith [hτ.1])).2.comp τ hneg hmaps).congr_deriv
        (show f (o₂ (-τ)) * (-1) = -f (o₂ (-τ)) by ring)
      exact (d1.sub d2).congr_deriv (by ring)
  have hφ_c : ContinuousOn φ (Icc 0 T) := fun τ hτ => (hφ_d τ hτ).continuousWithinAt
  have hφ_0 : φ 0 = 0 := by simp [φ, h₀]
  let S : Set ℝ := {s ∈ Icc 0 T | ∀ r ∈ Icc 0 s, φ r = 0}
  have hs0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT⟩, fun r hr => by rw [le_antisymm hr.2 hr.1, hφ_0]⟩
  have hbdd : BddAbove S := ⟨T, fun _ hs => hs.1.2⟩
  set s₀ := sSup S
  have hs₀_lo : 0 ≤ s₀ := le_csSup hbdd hs0
  have hs₀_hi : s₀ ≤ T := csSup_le ⟨0, hs0⟩ fun _ hs => hs.1.2
  have hs₀_mem : s₀ ∈ S := ⟨⟨hs₀_lo, hs₀_hi⟩, fun r hr => by
    by_cases hlt : r < s₀
    · obtain ⟨s, hsS, hrs⟩ := exists_lt_of_lt_csSup ⟨0, hs0⟩ hlt; exact hsS.2 r ⟨hr.1, hrs.le⟩
    · rw [le_antisymm hr.2 (le_of_not_gt hlt)]
      by_cases h0r : (0 : ℝ) = s₀
      · rw [← h0r, hφ_0]
      · have hpos : 0 < s₀ := lt_of_le_of_ne hs₀_lo h0r
        have : (𝓝[Ico 0 s₀] s₀).NeBot := neBot_nhdsWithin_Ico hpos
        have hev : ∀ᶠ τ in 𝓝[Ico 0 s₀] s₀, φ τ = 0 :=
          eventually_of_mem self_mem_nhdsWithin fun τ (hτ : τ ∈ Ico 0 s₀) => by
            obtain ⟨s, hsS, hτs⟩ := exists_lt_of_lt_csSup ⟨0, hs0⟩ hτ.2; exact hsS.2 τ ⟨hτ.1, hτs.le⟩
        have hsub : Ico 0 s₀ ⊆ Icc 0 T := fun τ (hτ : τ ∈ Ico 0 s₀) => ⟨hτ.1, hτ.2.le.trans hs₀_hi⟩
        exact tendsto_nhds_unique ((hφ_c s₀ ⟨hs₀_lo, hs₀_hi⟩).mono hsub).tendsto
          (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))⟩
  have hs₀_eq : s₀ = T := by
    by_contra hne
    have hlt : s₀ < T := lt_of_le_of_ne hs₀_hi hne
    set δ := min (T - s₀) (1 / (2 * (K + 1)))
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hlt) (by positivity)
    have hδ_hi : s₀ + δ ≤ T := by linarith [min_le_left (T - s₀) (1 / (2 * (K + 1)))]
    obtain ⟨sm, hsm_mem, hsm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith : s₀ ≤ s₀ + δ))
      (continuous_abs.comp_continuousOn (hφ_c.mono (Icc_subset_Icc hs₀_lo hδ_hi)))
    set M := |φ sm|
    have hM_nn : 0 ≤ M := abs_nonneg _
    have hmvt : |φ sm - φ s₀| ≤ (K * M) * (sm - s₀) := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := fun τ => -(f (o₁ (-τ)) - f (o₂ (-τ)))) (s := Icc s₀ sm)
        (fun τ hτ => (hφ_d τ ⟨hs₀_lo.trans hτ.1, hτ.2.trans (hsm_mem.2.trans hδ_hi)⟩).mono
          (Icc_subset_Icc hs₀_lo (hsm_mem.2.trans hδ_hi)))
        (fun τ hτ => by
          rw [Real.norm_eq_abs, abs_neg]
          calc |f (o₁ (-τ)) - f (o₂ (-τ))|
              ≤ K * |φ τ| := hLf _ (h₁ (-τ) (by linarith [hs₀_lo, hτ.1])).1 _ (h₂ (-τ) (by linarith [hs₀_lo, hτ.1])).1
            _ ≤ K * M := mul_le_mul_of_nonneg_left (hsm ⟨hτ.1, hτ.2.trans hsm_mem.2⟩) hK)
        (convex_Icc s₀ sm) ⟨le_rfl, hsm_mem.1⟩ ⟨hsm_mem.1, le_rfl⟩
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsm_mem.1)] using h
    rw [hs₀_mem.2 s₀ ⟨hs₀_lo, le_rfl⟩, sub_zero] at hmvt
    have hKδ_lt : K * δ < 1 := by
      have hδ2 : δ ≤ 1 / (2 * (K + 1)) := min_le_right _ _
      have hmul : (K + 1) * (1 / (2 * (K + 1))) = 1 / 2 := by field_simp
      nlinarith
    have hM0 : M = 0 := by nlinarith [hsm_mem.2, mul_nonneg hK hM_nn]
    have hmem : s₀ + δ ∈ S := ⟨⟨by linarith, hδ_hi⟩, fun r hr => by
      by_cases hrs : r ≤ s₀
      · exact hs₀_mem.2 r ⟨hr.1, hrs⟩
      · exact abs_eq_zero.mp (le_antisymm ((hsm ⟨le_of_not_ge hrs, hr.2⟩).trans_eq hM0) (abs_nonneg _))⟩
    linarith [le_csSup hbdd hmem]
  have h0 : φ T = 0 := hs₀_mem.2 T ⟨hT, hs₀_eq.symm.le⟩
  exact sub_eq_zero.mp (by simpa [φ, T] using h0)

theorem fastCorrection_unique {p : Model} (hL : 0 < p.L) {n : ℕ} {g : Chart} {r : Contact}
    {B : Box} {c : ℝ} {w v u₁ u₂ : X} (hc : chartOK p n g B)
    (hr : reduced p n g r w) (_hs : simple p n g r B c)
    (h₁ : fastCorrection p n g r B v u₁) (h₂ : fastCorrection p n g r B v u₂) :
    u₁ = u₂ := by
  obtain ⟨o₁, ho1_0, _, ho1_d, y₁, hy1, _, hu1⟩ := h₁
  obtain ⟨o₂, ho2_0, _, ho2_d, y₂, hy2, _, hu2⟩ := h₂
  have ho_r := hr.2.2.1 r.T ⟨hr.1.le, le_rfl⟩
  have hcrit_lt : |critical g r| < g.A := by
    have hlow_eq : g.low r.v = critical g r := ho_r.2.2.2.2.2.1 hr.2.2.2.2.2.1
    rw [← hlow_eq]; exact ho_r.2.1
  have hρ_lt : B.ρ < g.A := (le_max_left B.ρ (2 * Real.sqrt B.b)).trans_lt hc.1
  have hsub_A : ∀ a ∈ Icc (critical g r) B.ρ, |a| < g.A := fun a ha => by
    rw [abs_lt] at hcrit_lt ⊢; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hsp_cd : ∀ a ∈ Icc (critical g r) B.ρ, ContDiffAt ℝ 2 (fun b => speed p n g b r.v) a :=
    fun a ha => by
      have hinv := (hc.2.2.2.2.2.2 r.v ho_r.1 a (hsub_A a ha)).1
      have hU : ContDiffAt ℝ 2 (fun b : ℝ => g.U b r.v) a :=
        ContDiffAt.comp (f := fun b : ℝ => (b, r.v)) a
          (hinv.2.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 5))
          (contDiffAt_id.prodMk contDiffAt_const)
      have hF : ContDiffAt ℝ 2 (fun b : ℝ => F p n 0 (g.U b r.v) r.v) a :=
        ContDiffAt.comp (f := fun b : ℝ => ((0 : ℝ), g.U b r.v, r.v)) a
          ((contDiffAt_F hL n hinv.2.2.2.1).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
          ((contDiffAt_const (c := (0 : ℝ))).prodMk (hU.prodMk contDiffAt_const))
      exact (avgCLM.contDiff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp a hF
  have hLip : ∃ K ≥ (0 : ℝ), ∀ x ∈ Icc (critical g r) B.ρ, ∀ y ∈ Icc (critical g r) B.ρ,
      |speed p n g x r.v - speed p n g y r.v| ≤ K * |x - y| := by
    have hd_c : ContinuousOn (fun a => deriv (fun b => speed p n g b r.v) a) (Icc (critical g r) B.ρ) :=
      fun a ha =>
        ((hsp_cd a ha).fderiv_right (m := 1) (by norm_num) |>.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_c
    refine ⟨max K 0, le_max_right _ _, fun x hx y hy => ?_⟩
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun b => speed p n g b r.v) (s := Icc (critical g r) B.ρ)
      (fun a ha => (hsp_cd a ha).differentiableAt (by norm_num))
      (fun a ha => (hK a ha).trans (le_max_left _ _))
      (convex_Icc _ _) hy hx
  have ho_eq : ∀ t ≤ 0, o₁ t = o₂ t := ode_backwards_unique hLip (by rw [ho1_0, ho2_0])
    (fun t ht => ⟨Ioc_subset_Icc_self (ho1_d t ht).1, (ho1_d t ht).2⟩)
    (fun t ht => ⟨Ioc_subset_Icc_self (ho2_d t ht).1, (ho2_d t ht).2⟩)
  have hst_bd : ∃ M ≥ (0 : ℝ), ∀ a ∈ Icc (critical g r) B.ρ, ∀ z : X,
      ‖stable p n g r a z‖ ≤ M * ‖z‖ := by
    have htan_c : ContinuousOn (fun b : ℝ => deriv (fun c => g.U c r.v) b) (Icc (critical g r) B.ρ) :=
      fun a ha => by
        have hinv := (hc.2.2.2.2.2.2 r.v ho_r.1 a (hsub_A a ha)).1
        have hU : ContDiffAt ℝ 3 (fun b : ℝ => g.U b r.v) a :=
          ContDiffAt.comp (f := fun b : ℝ => (b, r.v)) a
            (hinv.2.2.2.2.1.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 5))
            (contDiffAt_id.prodMk contDiffAt_const)
        exact ((hU.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
    have hDF_c : ContinuousOn (fun b : ℝ => fderiv ℝ (fun u => F p n 0 u r.v) (g.U b r.v))
        (Icc (critical g r) B.ρ) := fun a ha => by
      have hinv := (hc.2.2.2.2.2.2 r.v ho_r.1 a (hsub_A a ha)).1
      have hU : ContDiffAt ℝ 2 (fun b : ℝ => g.U b r.v) a :=
        ContDiffAt.comp (f := fun b : ℝ => (b, r.v)) a
          (hinv.2.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 5))
          (contDiffAt_id.prodMk contDiffAt_const)
      have hF : ContDiffAt ℝ 2 (fun u : X => F p n 0 u r.v) (g.U a r.v) :=
        ContDiffAt.comp (f := fun u : X => ((0 : ℝ), u, r.v)) (g.U a r.v)
          ((contDiffAt_F hL n hinv.2.2.2.1).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
          ((contDiffAt_const (c := (0 : ℝ))).prodMk (contDiffAt_id.prodMk contDiffAt_const))
      exact (ContinuousAt.comp (f := fun b : ℝ => g.U b r.v)
        (hF.continuousAt_fderiv (by norm_num)) hU.continuousAt).continuousWithinAt
    obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn htan_c
    obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hDF_c
    refine ⟨(1 + max M1 0) * max M2 0, by positivity, fun a ha z => ?_⟩
    set w := fderiv ℝ (fun u => F p n 0 u r.v) (g.U a r.v) z
    have hw : ‖w‖ ≤ max M2 0 * ‖z‖ :=
      ((fderiv ℝ (fun u => F p n 0 u r.v) (g.U a r.v)).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right ((hM2 a ha).trans (le_max_left _ _)) (norm_nonneg z))
    have ha_le : |avg w| ≤ ‖w‖ := lp.norm_apply_le_norm (by simp : (2 : ENNReal) ≠ 0) w 0
    have ht_le : ‖deriv (fun c => g.U c r.v) a‖ ≤ max M1 0 := (hM1 a ha).trans (le_max_left _ _)
    calc ‖stable p n g r a z‖
        = ‖w - avg w • deriv (fun c => g.U c r.v) a‖ := rfl
      _ ≤ ‖w‖ + |avg w| * ‖deriv (fun c => g.U c r.v) a‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le w (avg w • deriv (fun c => g.U c r.v) a)
      _ ≤ ‖w‖ + ‖w‖ * max M1 0 := add_le_add_right
          (mul_le_mul ha_le ht_le (norm_nonneg _) (norm_nonneg _)) _
      _ = (1 + max M1 0) * ‖w‖ := by ring
      _ ≤ (1 + max M1 0) * (max M2 0 * ‖z‖) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = (1 + max M1 0) * max M2 0 * ‖z‖ := by ring
  obtain ⟨M, hM, hstM⟩ := hst_bd
  have hy_eq : ∀ s ≤ 0, y₁ s 0 = y₂ s 0 := fun s hs => by
    have h1s := (hy1 s hs).1
    rw [ho_eq s hs] at h1s
    have hsub := mild_sub zero_le_one (fun _ (ht : _ ∈ Icc s 0) => ht.1) h1s (hy2 s hs).1
    have h0 := mild_zero_of_linear_bound zero_le_one hs hM hsub fun t ht => by
      have htm : t ≤ 0 := ht.2.le
      rw [← ho_eq t htm]
      have hlin : stable p n g r (o₁ t) (y₁ s t) - stable p n g r (o₁ t) (y₂ s t) =
          stable p n g r (o₁ t) (y₁ s t - y₂ s t) := by
        unfold stable transverse; simp only [map_sub, avg, lp.coeFn_sub, Pi.sub_apply]
        rw [sub_smul]; abel
      rw [hlin]
      exact hstM (o₁ t) (Ioc_subset_Icc_self (ho1_d t htm).1) (y₁ s t - y₂ s t)
    exact sub_eq_zero.mp (h0 0 ⟨hs, le_rfl⟩)
  rw [hu1, hu2]; congr 1
  exact setIntegral_congr_fun measurableSet_Iic hy_eq

theorem finitePart_unique_of_injective {p : Model} (hL : 0 < p.L) {n : ℕ} {g : Chart}
    {r : Contact} {B : Box} {w : X} {x : Input} {P₁ P₂ : X}
    (hc : chartOK p n g B) (hr : reduced p n g r w)
    (h_inj : ∀ t ∈ Ioo 0 r.T, ∀ y : X, proj n y = y →
      lap p y (-fderiv ℝ (fun u => F p n 0 u (r.path t)) (g.lower (r.path t)) y) → y = 0)
    (h₁ : finitePart p n g r x P₁) (h₂ : finitePart p n g r x P₂) :
    P₁ = P₂ := by
  obtain ⟨z₁, hz₁, _, K₁, Q₁, hinc₁, hm₁, ht₁⟩ := h₁
  obtain ⟨z₂, hz₂, _, K₂, Q₂, hinc₂, hm₂, ht₂⟩ := h₂
  have hz_eq : ∀ t ≥ 0, z₁ t = z₂ t := frozen_unique hL hz₁ hz₂
  have hmem_eq : ∫ s in Ici (0 : ℝ), (G p n 0 (z₁ s) (proj n (down p x.2)) - slow p n g (proj n (down p x.2))) =
      ∫ s in Ici (0 : ℝ), (G p n 0 (z₂ s) (proj n (down p x.2)) - slow p n g (proj n (down p x.2))) :=
    setIntegral_congr_fun measurableSet_Ici fun s hs => by rw [hz_eq s hs]
  have hK_eq : ∀ t ∈ Ioo 0 r.T, K₁ t = K₂ t := fun t ht => by
    obtain ⟨V₁, R₁, hl1, hp1, hR1, hK1⟩ := hinc₁ t ht
    obtain ⟨V₂, R₂, hl2, hp2, hR2, hK2⟩ := hinc₂ t ht
    have hV : V₁ = V₂ := by
      ext j; have h1 := hl1 j; have h2 := hl2 j
      change V₁ j - slow p n g (r.path t) j = -μ p j * r.path t j at h1
      change V₂ j - slow p n g (r.path t) j = -μ p j * r.path t j at h2
      linarith
    have hR_sub : proj n (R₁ - R₂) = R₁ - R₂ := by
      rw [← projCLM_eq_proj, map_sub, projCLM_eq_proj, projCLM_eq_proj, hp1, hp2]
    have hR_lap : lap p (R₁ - R₂)
        (-fderiv ℝ (fun u => F p n 0 u (r.path t)) (g.lower (r.path t)) (R₁ - R₂)) := fun j => by
      have h1 := hR1 j; have h2 := hR2 j
      rw [hV] at h1
      have hsub := congrArg₂ (· - ·) h1 h2
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_neg, Pi.neg_apply, map_sub] at hsub ⊢
      linarith
    have hR : R₁ = R₂ := sub_eq_zero.mp (h_inj t ht (R₁ - R₂) hR_sub hR_lap)
    rw [hK1, hK2, hR]
  have hQ_eq : ∀ τ ∈ Ico 0 r.T, ∀ t ∈ Icc 0 τ, Q₁ t = Q₂ t := fun τ hτ => by
    have hs_c : ContinuousOn (fun t => fderiv ℝ (slow p n g) (r.path t)) (Icc 0 τ) := fun t ht => by
      have ho := hr.2.2.1 t ⟨ht.1, ht.2.trans hτ.2.le⟩
      have hp := hr.2.2.2.2.1 t ⟨ht.1, lt_of_le_of_lt ht.2 hτ.2⟩
      have hcd := contDiffAt_slow_of_onLower hL hc ho hp
      exact (hcd.continuousAt_fderiv (by simp)).comp_continuousWithinAt
        ((hr.2.1.2.1 t ⟨ht.1, ht.2.trans hτ.2.le⟩).mono (Icc_subset_Icc_right hτ.2.le))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hs_c
    have hsub := mild_sub zero_le_one (fun _ (ht : _ ∈ Icc 0 τ) => ht.1)
      (mild_mono hm₁ (Icc_subset_Ico_right hτ.2))
      (by rw [hmem_eq]; exact mild_mono hm₂ (Icc_subset_Ico_right hτ.2))
    have h0 := mild_zero_of_linear_bound zero_le_one hτ.1 (le_max_right M 0) hsub fun t ht => by
      have htI : t ∈ Ioo 0 r.T := ⟨ht.1, ht.2.trans hτ.2⟩
      rw [hK_eq t htI, add_sub_add_right_eq_sub, ← map_sub]
      exact ((fderiv ℝ (slow p n g) (r.path t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hM t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)) (norm_nonneg _))
    exact fun t ht => sub_eq_zero.mp (h0 t ht)
  have hev : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      Q₁ (r.T - d) - (Real.log d / (4 * κ p n g r)) • psi p n g r =
      Q₂ (r.T - d) - (Real.log d / (4 * κ p n g r)) • psi p n g r :=
    eventually_of_mem (Ioo_mem_nhdsGT hr.1) fun d hd => by
      rw [hQ_eq (r.T - d) ⟨by linarith [hd.2], by linarith [hd.1]⟩ (r.T - d) ⟨by linarith [hd.2], le_rfl⟩]
  exact tendsto_nhds_unique ht₁ (ht₂.congr' (hev.mono fun _ h => h.symm))

theorem third_unique_of_injective {p : Model} (hL : 0 < p.L) {n : ℕ} {g : Chart}
    {r : Contact} {B : Box} {c : ℝ} {A : Airy} {w : X} {x : Input} {y₁ y₂ : Exit}
    (hc : chartOK p n g B) (hr : reduced p n g r w) (hs : simple p n g r B c)
    (h_inj : ∀ t ∈ Ioo 0 r.T, ∀ y : X, proj n y = y →
      lap p y (-fderiv ℝ (fun u => F p n 0 u (r.path t)) (g.lower (r.path t)) y) → y = 0)
    (h₁ : third p n g r B A x y₁) (h₂ : third p n g r B A x y₂) :
    y₁ = y₂ := by
  obtain ⟨P₁, C₁, hf₁, hp₁, hq₁, ho₁⟩ := h₁
  obtain ⟨P₂, C₂, hf₂, hp₂, hq₂, ho₂⟩ := h₂
  have hP : P₁ = P₂ := finitePart_unique_of_injective hL hc hr h_inj hf₁ hf₂
  subst hP
  have hC : C₁ = C₂ := by
    have hlow_eq : g.low r.v = critical g r := (hr.2.2.1 r.T ⟨hr.1.le, le_rfl⟩).2.2.2.2.2.1 hr.2.2.2.2.2.1
    have hsafe := (hc.2.2.2.2.2.2 r.v (hr.2.2.1 r.T ⟨hr.1.le, le_rfl⟩).1 (critical g r)
      (hlow_eq ▸ (hr.2.2.1 r.T ⟨hr.1.le, le_rfl⟩).2.1)).1.2.2.2.1
    exact polePart_unique hL hs hsafe hp₁ hp₂
  subst hC
  obtain ⟨hT, hv⟩ := quadratures_unique hq₁ hq₂
  have hu : y₁.2.2 = y₂.2.2 := by
    rw [hv] at ho₁; exact fastCorrection_unique hL hc hr hs ho₁ ho₂
  exact Prod.ext hT (Prod.ext hv hu)

end FoldExit.PDE
