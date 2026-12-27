module

public import Solution.Incoming.StripHelpers

public section

/-! # Stability of mild solutions under small residuals

Work on a fixed physical-time interval. The source need only be
Lipschitz on the visited states. This allows the interval to be chosen
first, before the parameter is made small.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

lemma heat_difference (p : Model) {t : ℝ} (ht : 0 ≤ t) (u v : X) :
    ‖heat p t u - heat p t v‖ ≤ ‖u-v‖ := by
  rw [← heatCLM_eq_heat p t ht, ← heatCLM_eq_heat p t ht, ← map_sub, heatCLM_eq_heat]
  exact norm_heat_le p ht _

lemma mild_stability {p : Model} {n : ℕ} {T L A : ℝ}
    (hT : 0 ≤ T) (hL : 0 < L) (hA : 0 ≤ A) {u₀ : X} {u v f g : ℝ → X}
    (hu : mild p n 1 0 (Icc 0 T) u₀ f u) (hv : mild p n 1 0 (Icc 0 T) u₀ g v)
    (hfg : ∀ x ∈ Icc 0 T, ‖f x - g x‖ ≤ A + L*‖u x - v x‖) :
    ∀ t ∈ Icc 0 T, ‖u t - v t‖ ≤ Real.exp (L*T) * (T*A) := by
  let d := fun x => ‖u x - v x‖
  have hd : ContinuousOn d (Icc 0 T) := (hu.2.1.sub hv.2.1).norm
  have h : ∀ t ∈ Icc 0 T,
      d t ≤ T*A + (∫ _ in (0:ℝ)..t, (0:ℝ)) + L*∫ x in (0:ℝ)..t, d x := by
    intro t ht
    obtain ⟨_,hi,hu'⟩ := hu.2.2 t ht
    obtain ⟨_,hj,hv'⟩ := hv.2.2 t ht
    have hd' : IntervalIntegrable d volume 0 t := (hd.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    dsimp only [d]
    rw [hu',hv',add_sub_add_left_eq_sub,← intervalIntegral.integral_sub hi hj]
    calc
      _ ≤ ∫ x in (0:ℝ)..t, A + L*d x := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall ?_)
          (intervalIntegrable_const.add (hd'.const_mul L))
        intro x hx
        exact (heat_difference p (mul_nonneg zero_le_one (sub_nonneg.mpr hx.2)) _ _).trans
          (hfg x ⟨hx.1.le,hx.2.trans ht.2⟩)
      _ ≤ _ := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (hd'.const_mul L),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
          intervalIntegral.integral_const,smul_eq_mul,sub_zero,smul_zero,add_zero]
        exact add_le_add (mul_le_mul_of_nonneg_right ht.2 hA) le_rfl
  intro t ht
  have hh := gronwall_forcing_exp hT hL hd continuousOn_const h t ht
  simp only [mul_zero,intervalIntegral.integral_zero,add_zero,sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL.le)) (mul_nonneg hT hA))

lemma locally_uniform_limit {u : ℝ → ℝ → X}
    (h : ∀ T ≥ (0:ℝ), ∀ ε > (0:ℝ), ∃ s ∈ 𝓝[>] (0:ℝ),
      ∀ a ∈ s, ∀ b ∈ s, ∀ t ∈ Icc 0 T, ‖u a t - u b t‖ ≤ ε) :
    ∃ y : ℝ → X, ∀ T ≥ (0:ℝ), TendstoUniformlyOn u y (𝓝[>] 0) (Icc 0 T) := by
  have hl : ∀ t : ℝ, ∃ w : X, 0 ≤ t → Tendsto (fun e => u e t) (𝓝[>] 0) (𝓝 w) := by
    intro t
    by_cases ht : 0 ≤ t
    · suffices ∃ w, Tendsto (fun e => u e t) (𝓝[>] 0) (𝓝 w) from
        ⟨this.choose,fun _ => this.choose_spec⟩
      apply cauchy_map_iff_exists_tendsto.mp
      refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
      intro ε hε
      obtain ⟨s,hs,hc⟩ := h t ht (ε/2) (half_pos hε)
      refine ⟨(fun e => u e t) '' s,image_mem_map hs,?_⟩
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      rw [dist_eq_norm]
      exact (hc a ha b hb _ (right_mem_Icc.mpr ht)).trans_lt (half_lt_self hε)
    exact ⟨0,fun ht' => (ht ht').elim⟩
  choose y hy using hl
  refine ⟨y,?_⟩
  intro T hT
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨s,hs,hc⟩ := h T hT (ε/2) (half_pos hε)
  filter_upwards [hs] with b hb
  intro t ht
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (le_of_tendsto ((hy t ht.1).sub tendsto_const_nhds).norm
    (show ∀ᶠ a in 𝓝[>] 0, ‖u a t - u b t‖ ≤ ε/2 from
      Eventually.mono hs fun a ha => hc a ha b hb t ht)) (half_lt_self hε)

/-- A locally uniform limit of mild solutions is mild, including the
projection condition and the integral in the ambient Hilbert space. -/
lemma mild_uniform_limit {p : Model} {n : ℕ} {u₀ : X} {u f : ℝ → ℝ → X} {y g : ℝ → X}
    (h : ∀ T ≥ (0:ℝ), ∀ᶠ e in 𝓝[>] 0,
      mild p n 1 0 (Icc 0 T) u₀ (f e) (u e) ∧ ContinuousOn (f e) (Icc 0 T))
    (hu : ∀ T ≥ (0:ℝ), TendstoUniformlyOn u y (𝓝[>] 0) (Icc 0 T))
    (hf : ∀ T ≥ (0:ℝ), TendstoUniformlyOn f g (𝓝[>] 0) (Icc 0 T)) :
    mild p n 1 0 (Ici 0) u₀ g y := by
  have hcont : ∀ T ≥ (0:ℝ), ContinuousOn y (Icc 0 T) := fun T hT =>
    (hu T hT).continuousOn ((h T hT).mono fun _ he => he.1.2.1).frequently
  refine ⟨?_,?_,?_⟩
  · have h0 := (hu 0 le_rfl).tendsto_at (left_mem_Icc.mpr le_rfl)
    exact tendsto_nhds_unique_of_eventuallyEq h0 tendsto_const_nhds
      ((h 0 le_rfl).mono fun _ he => he.1.1)
  · intro t ht
    have ht0 : 0 ≤ t := ht
    apply (hcont (t+1) (by linarith) t ⟨ht0,by linarith⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
      (Iio_mem_nhds (by linarith : t < t+1))] with y hy hy'
    exact ⟨hy,le_of_lt hy'⟩
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hmem := right_mem_Icc.mpr ht0
  have htend := (hu t ht0).tendsto_at hmem
  have hproj := (projCLM n).continuous.continuousAt.tendsto.comp htend
  have hp : proj n (y t) = y t := by
    rw [← projCLM_eq_proj]
    exact tendsto_nhds_unique_of_eventuallyEq hproj htend
      (by filter_upwards [h t ht0] with e he
          simp only [Function.comp_apply,projCLM_eq_proj]
          exact (he.1.2.2 _ hmem).1)
  let H := fun (a : ℝ → X) (s : ℝ) => heat p (1*(t-s)) (a s)
  have hc : ∀ᶠ e in 𝓝[>] 0, ContinuousOn (H (f e)) (Icc 0 t) := by
    filter_upwards [h t ht0] with e he
    exact continuousOn_heat_apply_pair p
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun s hs => mul_nonneg zero_le_one (sub_nonneg.mpr hs.2)) he.2
  have hh : TendstoUniformlyOn (fun e => H (f e)) (H g) (𝓝[>] 0) (Icc 0 t) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hf t ht0) ε hε] with e he
    intro s hs
    have hfr := he s hs
    rw [dist_eq_norm] at hfr ⊢
    exact (heat_difference p (mul_nonneg zero_le_one (sub_nonneg.mpr hs.2)) _ _).trans_lt hfr
  have hi : IntervalIntegrable (H g) volume 0 t := (hh.continuousOn hc.frequently).intervalIntegrable_of_Icc ht0
  refine ⟨hp,hi,?_⟩
  rw [← uIcc_of_le ht0] at hc hh
  have hlim := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn (μ := volume) hc hh
  refine tendsto_nhds_unique_of_eventuallyEq htend (tendsto_const_nhds.add hlim) ?_
  filter_upwards [h t ht0] with e he
  exact (he.1.2.2 _ hmem).2.2

end FoldExit.Incoming
