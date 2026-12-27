module

public import Solution.Spectral.Scale
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

public section

/-! # Semigroup & Mild Solution Theory

Basic properties of the Neumann heat semigroup `heat p` and `mild` solutions
(for any rank `n : ℕ`, including PDE rank `n = 0`):
- `continuousOn_heat_apply_pair` and `continuousOn_duhamel`
- Restriction, monotonicity, and gluing of `mild` solutions
- Mean equation `avg_mild`, `hasDerivAt_avg_mild`, and `avg_v_eq`
- Local Banach contraction existence (`mild_picard_exist`)
- Parabolic smoothing bound (`mild_normS_bound`)
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical
namespace FoldExit.PDE

open FoldExit.Spectral

/-! ### Strong continuity of applied heat semigroup and Duhamel integral -/

theorem continuousOn_heat_apply_pair (p : Model) {α : Type*} [TopologicalSpace α]
    {s : α → ℝ} {u : α → X} {A : Set α}
    (hs : ContinuousOn s A) (hs_nn : ∀ a ∈ A, 0 ≤ s a) (hu : ContinuousOn u A) :
    ContinuousOn (fun a => heat p (s a) (u a)) A := by
  intro a₀ ha₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 := ((FoldExit.Spectral.continuousOn_heat p (u a₀)).comp hs hs_nn) a₀ ha₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds] at h1
  have h2 := hu a₀ ha₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds] at h2
  filter_upwards [h1 (ε / 2) (half_pos hε), h2 (ε / 2) (half_pos hε), self_mem_nhdsWithin] with a ha1 ha2 haA
  have htri : dist (heat p (s a) (u a)) (heat p (s a₀) (u a₀)) ≤
      ‖heat p (s a) (u a) - heat p (s a) (u a₀)‖ +
      ‖heat p (s a) (u a₀) - heat p (s a₀) (u a₀)‖ := by
    rw [dist_eq_norm]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hlip : ‖heat p (s a) (u a) - heat p (s a) (u a₀)‖ ≤ ‖u a - u a₀‖ := by
    rw [← heatCLM_eq_heat p (s a) (hs_nn a haA), ← heatCLM_eq_heat p (s a) (hs_nn a haA),
      ← map_sub, heatCLM_eq_heat]
    exact norm_heat_le p (hs_nn a haA) _
  rw [dist_eq_norm] at ha1 ha2
  dsimp only [Function.comp_apply] at ha1
  linarith

theorem continuousOn_duhamel (p : Model) {d s T : ℝ} (hd : 0 ≤ d) (hsT : s ≤ T)
    {b : ℝ → X} (hb : ContinuousOn b (Icc s T)) :
    ContinuousOn (fun t => ∫ r in s..t, heat p (d * (t - r)) (b r)) (Icc s T) := by
  have : CompactSpace (Icc s T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Icc s T) := ⟨⟨s, le_rfl, hsT⟩⟩
  obtain ⟨M, hM_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  have hM : 0 ≤ M := (norm_nonneg (b s)).trans (hM_bd s ⟨le_rfl, hsT⟩)
  have hb_int : ∀ t ∈ Icc s T,
      IntervalIntegrable (fun r => heat p (d * (t - r)) (b r)) volume s t := fun t ht =>
    (continuousOn_heat_apply_pair p
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun r (hr : r ∈ Icc s t) => mul_nonneg hd (sub_nonneg.mpr hr.2))
      (hb.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let K : Set (ℝ × ℝ) := {q | s ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ T}
  have hK_comp : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ (fun q hq =>
      ⟨⟨hq.1.trans hq.2.1, hq.2.2⟩, ⟨hq.1, hq.2.1.trans hq.2.2⟩⟩)
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter (isClosed_le continuous_fst continuous_const))
  have hcont_K : ContinuousOn (fun q : ℝ × ℝ => heat p (d * (q.1 - q.2)) (b q.2)) K :=
    continuousOn_heat_apply_pair p
      (continuousOn_const.mul (continuousOn_fst.sub continuousOn_snd))
      (fun q hq => mul_nonneg hd (sub_nonneg.mpr hq.2.1))
      (hb.comp continuousOn_snd fun q hq => ⟨hq.1, hq.2.1.trans hq.2.2⟩)
  have huc := hK_comp.uniformContinuousOn_of_continuous hcont_K
  rw [Metric.uniformContinuousOn_iff] at huc
  set η : ℝ := ε / (2 * (T - s + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, huc_bd⟩ := huc η hη
  set δ₂ : ℝ := ε / (2 * (M + 1))
  have hδ₂ : 0 < δ₂ := by positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist => ?_⟩
  rw [dist_eq_norm]
  have hd_abs : |t - t₀| < min δ₁ δ₂ := by rwa [← Real.dist_eq]
  have hdiff_le : ∀ a b₁ : ℝ, a ∈ Icc s T → b₁ ∈ Icc s T → a ≤ b₁ →
      b₁ - a < min δ₁ δ₂ →
      ‖(∫ r in s..b₁, heat p (d * (b₁ - r)) (b r)) -
       (∫ r in s..a, heat p (d * (a - r)) (b r))‖ < ε := by
    intro a b₁ ha hb₁ hab hba
    have hi1 : IntervalIntegrable (fun r => heat p (d * (b₁ - r)) (b r)) volume s a :=
      (hb_int b₁ hb₁).mono_set (by rw [uIcc_of_le ha.1, uIcc_of_le hb₁.1]; exact Icc_subset_Icc_right hab)
    have hi2 : IntervalIntegrable (fun r => heat p (d * (b₁ - r)) (b r)) volume a b₁ :=
      (hb_int b₁ hb₁).mono_set (by rw [uIcc_of_le hab, uIcc_of_le hb₁.1]; exact Icc_subset_Icc_left ha.1)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_right_comm]
    have hpart1 : ‖(∫ r in s..a, heat p (d * (b₁ - r)) (b r)) -
        (∫ r in s..a, heat p (d * (a - r)) (b r))‖ ≤ η * (a - s) := by
      rw [← intervalIntegral.integral_sub hi1 (hb_int a ha)]
      calc ‖∫ r in s..a, (heat p (d * (b₁ - r)) (b r) - heat p (d * (a - r)) (b r))‖
          ≤ ∫ r in s..a, η := by
            refine intervalIntegral.norm_integral_le_of_norm_le ha.1 ?_
              (Continuous.intervalIntegrable continuous_const _ _)
            refine ae_of_all _ fun r hr => ?_
            have hq1 : (b₁, r) ∈ K := ⟨hr.1.le, hr.2.trans hab, hb₁.2⟩
            have hq2 : (a, r) ∈ K := ⟨hr.1.le, hr.2, ha.2⟩
            have hd_q : dist (b₁, r) (a, r) < δ₁ := by
              rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]
              exact max_lt (hba.trans_le (min_le_left _ _)) hδ₁
            have hbd := (huc_bd (b₁, r) hq1 (a, r) hq2 hd_q).le
            simpa only [dist_eq_norm] using hbd
        _ = η * (a - s) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hpart2 : ‖∫ r in a..b₁, heat p (d * (b₁ - r)) (b r)‖ ≤ M * (b₁ - a) := by
      calc ‖∫ r in a..b₁, heat p (d * (b₁ - r)) (b r)‖
          ≤ ∫ r in a..b₁, M := by
            refine intervalIntegral.norm_integral_le_of_norm_le hab ?_
              (Continuous.intervalIntegrable continuous_const _ _)
            refine ae_of_all _ fun r hr => ?_
            exact (norm_heat_le p (mul_nonneg hd (sub_nonneg.mpr hr.2)) _).trans
              (hM_bd r ⟨ha.1.trans hr.1.le, hr.2.trans hb₁.2⟩)
        _ = M * (b₁ - a) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have h1_lt : η * (a - s) < ε / 2 := by
      have : η * (T - s + 1) = ε / 2 := by simp only [η]; field_simp
      have : a - s < T - s + 1 := by linarith [ha.2]
      nlinarith [hη]
    have h2_lt : M * (b₁ - a) < ε / 2 := by
      have : (M + 1) * δ₂ = ε / 2 := by simp only [δ₂]; field_simp
      nlinarith [hba.trans_le (min_le_right _ _), hM, hδ₂]
    linarith [norm_add_le
      ((∫ r in s..a, heat p (d * (b₁ - r)) (b r)) - (∫ r in s..a, heat p (d * (a - r)) (b r)))
      (∫ r in a..b₁, heat p (d * (b₁ - r)) (b r))]
  rcases le_total t₀ t with h | h
  · exact hdiff_le t₀ t ht₀ ht h (by rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hd_abs)
  · rw [norm_sub_rev]
    exact hdiff_le t t₀ ht ht₀ h (by
      rwa [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at hd_abs)

/-! ### Basic structural properties of `mild` -/

theorem mild_mono {p : Model} {n : ℕ} {d s : ℝ} {I J : Set ℝ} {initial : X} {b y : ℝ → X}
    (h : mild p n d s I initial b y) (hJI : J ⊆ I) :
    mild p n d s J initial b y :=
  ⟨h.1, h.2.1.mono hJI, fun t ht => h.2.2 t (hJI ht)⟩

theorem mild_restrict_right {p : Model} {n : ℕ} {d s s₁ T : ℝ} {initial : X} {b y : ℝ → X}
    (hd : 0 ≤ d) (hs : s ≤ s₁) (hs₁ : s₁ ≤ T)
    (h : mild p n d s (Icc s T) initial b y) :
    mild p n d s₁ (Icc s₁ T) (y s₁) b y := by
  refine ⟨rfl, h.2.1.mono (Icc_subset_Icc_left hs), fun t ht => ?_⟩
  have hmem_s₁ : s₁ ∈ Icc s T := ⟨hs, hs₁⟩
  have hmem_t : t ∈ Icc s T := ⟨hs.trans ht.1, ht.2⟩
  obtain ⟨hpr, hint_t, heq_t⟩ := h.2.2 t hmem_t
  obtain ⟨_, hint_s₁, heq_s₁⟩ := h.2.2 s₁ hmem_s₁
  have hdt : 0 ≤ d * (t - s₁) := mul_nonneg hd (sub_nonneg.mpr ht.1)
  have hds₁ : 0 ≤ d * (s₁ - s) := mul_nonneg hd (sub_nonneg.mpr hs)
  have hsplit : ∫ r in s..t, heat p (d * (t - r)) (b r) =
      heat p (d * (t - s₁)) (∫ r in s..s₁, heat p (d * (s₁ - r)) (b r)) +
      ∫ r in s₁..t, heat p (d * (t - r)) (b r) := by
    have h1 : IntervalIntegrable (fun r => heat p (d * (t - r)) (b r)) volume s s₁ :=
      hint_t.mono_set (by rw [uIcc_of_le hs, uIcc_of_le (hs.trans ht.1)]; exact Icc_subset_Icc_right ht.1)
    have h2 : IntervalIntegrable (fun r => heat p (d * (t - r)) (b r)) volume s₁ t :=
      hint_t.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le (hs.trans ht.1)]; exact Icc_subset_Icc_left hs)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    congr 1
    rw [← heatCLM_eq_heat p (d * (t - s₁)) hdt,
      ← (heatCLM p (d * (t - s₁)) hdt).intervalIntegral_comp_comm hint_s₁]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
    rw [uIoc_of_le hs] at hr
    rw [heatCLM_eq_heat, ← heat_add p hdt (mul_nonneg hd (sub_nonneg.mpr hr.2))]
    congr 1; ring
  have hint_s₁t : IntervalIntegrable (fun r => heat p (d * (t - r)) (b r)) volume s₁ t :=
    hint_t.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le (hs.trans ht.1)]; exact Icc_subset_Icc_left hs)
  refine ⟨hpr, hint_s₁t, ?_⟩
  rw [heq_t, heq_s₁, hsplit]
  have hadd : heat p (d * (t - s₁)) (heat p (d * (s₁ - s)) initial +
      ∫ r in s..s₁, heat p (d * (s₁ - r)) (b r)) =
      heat p (d * (t - s)) initial +
      heat p (d * (t - s₁)) (∫ r in s..s₁, heat p (d * (s₁ - r)) (b r)) := by
    rw [← heatCLM_eq_heat p (d * (t - s₁)) hdt, map_add, heatCLM_eq_heat, heatCLM_eq_heat,
      ← heat_add p hdt hds₁, show d * (t - s₁) + d * (s₁ - s) = d * (t - s) by ring]
  rw [hadd, add_assoc]

private lemma duhamel_shift (p : Model) {d s s₁ t : ℝ} (hd : 0 ≤ d) (hs : s ≤ s₁) (hs₁t : s₁ ≤ t)
    {b : ℝ → X} (hint : IntervalIntegrable (fun r => heat p (d * (s₁ - r)) (b r)) volume s s₁) :
    IntervalIntegrable (fun r => heat p (d * (t - r)) (b r)) volume s s₁ ∧
    heat p (d * (t - s₁)) (∫ r in s..s₁, heat p (d * (s₁ - r)) (b r)) =
      ∫ r in s..s₁, heat p (d * (t - r)) (b r) := by
  have hdt : 0 ≤ d * (t - s₁) := mul_nonneg hd (sub_nonneg.mpr hs₁t)
  have hpt : ∀ r ∈ Ioc s s₁,
      heatCLM p (d * (t - s₁)) hdt (heat p (d * (s₁ - r)) (b r)) = heat p (d * (t - r)) (b r) := by
    intro r hr
    rw [heatCLM_eq_heat, ← heat_add p hdt (mul_nonneg hd (sub_nonneg.mpr hr.2))]
    congr 1; ring
  have hint' : IntervalIntegrable (fun r => heat p (d * (t - r)) (b r)) volume s s₁ := by
    have hcomp : IntervalIntegrable
        (fun r => heatCLM p (d * (t - s₁)) hdt (heat p (d * (s₁ - r)) (b r))) volume s s₁ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs] at hint ⊢
      exact (heatCLM p (d * (t - s₁)) hdt).integrable_comp hint
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs] at hcomp ⊢
    exact hcomp.congr_fun hpt measurableSet_Ioc
  refine ⟨hint', ?_⟩
  rw [← heatCLM_eq_heat p (d * (t - s₁)) hdt,
    ← (heatCLM p (d * (t - s₁)) hdt).intervalIntegral_comp_comm hint]
  exact intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => by
    rw [uIoc_of_le hs] at hr; exact hpt r hr)

theorem mild_glue {p : Model} {n : ℕ} {d s s₁ T : ℝ} {initial : X} {b y : ℝ → X}
    (hd : 0 ≤ d) (hs : s ≤ s₁) (_hs₁ : s₁ ≤ T)
    (h1 : mild p n d s (Icc s s₁) initial b y)
    (h2 : mild p n d s₁ (Icc s₁ T) (y s₁) b y) :
    mild p n d s (Icc s T) initial b y := by
  refine ⟨h1.1, ?_, fun t ht => ?_⟩
  · have hun : ContinuousOn y (Icc s s₁ ∪ Icc s₁ T) :=
      h1.2.1.union_of_isClosed h2.2.1 isClosed_Icc isClosed_Icc
    exact hun.mono fun t ht => (le_total t s₁).imp (fun h => ⟨ht.1, h⟩) (fun h => ⟨h, ht.2⟩)
  · by_cases ht1 : t ≤ s₁
    · exact h1.2.2 t ⟨ht.1, ht1⟩
    · have hge : s₁ ≤ t := le_of_not_ge ht1
      obtain ⟨hpr, hint2, heq2⟩ := h2.2.2 t ⟨hge, ht.2⟩
      obtain ⟨_, hint1, heq1⟩ := h1.2.2 s₁ ⟨hs, le_rfl⟩
      dsimp only at heq1 heq2 hint1 hint2
      obtain ⟨hint1', hshift⟩ := duhamel_shift p hd hs hge hint1
      have hdt : 0 ≤ d * (t - s₁) := mul_nonneg hd (sub_nonneg.mpr hge)
      have hds₁ : 0 ≤ d * (s₁ - s) := mul_nonneg hd (sub_nonneg.mpr hs)
      refine ⟨hpr, hint1'.trans hint2, ?_⟩
      change y t = heat p (d * (t - s)) initial + ∫ r in s..t, heat p (d * (t - r)) (b r)
      rw [heq2, heq1, ← heatCLM_eq_heat p (d * (t - s₁)) hdt, map_add,
        heatCLM_eq_heat, heatCLM_eq_heat, ← heat_add p hdt hds₁,
        show d * (t - s₁) + d * (s₁ - s) = d * (t - s) by ring,
        hshift, add_assoc, intervalIntegral.integral_add_adjacent_intervals hint1' hint2]

/-! ### Mean equation for `mild` solutions -/

theorem avg_mild {p : Model} {n : ℕ} {d s t : ℝ} {I : Set ℝ} {initial : X} {b y : ℝ → X}
    (hd : 0 ≤ d) (hst : s ≤ t) (ht : t ∈ I) (h : mild p n d s I initial b y) :
    avg (y t) = avg initial + ∫ r in s..t, avg (b r) := by
  obtain ⟨_, hint, heq⟩ := h.2.2 t ht
  dsimp only at hint heq
  have havg_eq : ∀ u : X, avgCLM u = avg u := fun _ => rfl
  rw [← havg_eq, heq, map_add, havg_eq, havg_eq]
  have h0 : avg (heat p (d * (t - s)) initial) = avg initial := by
    unfold avg
    rw [heat_apply p (d * (t - s)) (mul_nonneg hd (sub_nonneg.mpr hst)) initial 0,
      mu_zero, neg_zero, zero_mul, Real.exp_zero, one_mul]
  rw [h0]; congr 1
  have hcomm := avgCLM.intervalIntegral_comp_comm hint
  rw [← havg_eq, ← hcomm]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
  rw [uIoc_of_le hst] at hr
  simp only [havg_eq, avg,
    heat_apply p (d * (t - r)) (mul_nonneg hd (sub_nonneg.mpr hr.2)) (b r) 0,
    mu_zero, neg_zero, zero_mul, Real.exp_zero, one_mul]

theorem hasDerivAt_avg_mild {p : Model} {n : ℕ} {d s t T : ℝ} {initial : X} {b y : ℝ → X}
    (hd : 0 ≤ d) (h : mild p n d s (Icc s T) initial b y)
    (hb : ContinuousOn b (Icc s T)) (ht : t ∈ Ioo s T) :
    HasDerivAt (fun r => avg (y r)) (avg (b t)) t := by
  have hcont : ContinuousOn (fun r => avg (b r)) (Icc s T) :=
    avgCLM.continuous.comp_continuousOn hb
  have hderiv : HasDerivAt (fun r => avg initial + ∫ u in s..r, avg (b u)) (avg (b t)) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      ((hcont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hcont.continuousAt (Icc_mem_nhds ht.1 ht.2))
    simpa using h1.const_add (avg initial)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  exact avg_mild hd hr.1.le (Ioo_subset_Icc_self hr) h

theorem avg_G (p : Model) (n : ℕ) (e : ℝ) (u v : X) : avg (G p n e u v) = -1 := by
  simp [G, avg, flat_apply, proj_apply, Q_apply]

theorem avg_v_eq {p : Model} {n : ℕ} {e T : ℝ} {v₀ : X} {u v : ℝ → X}
    (he : 0 ≤ e)
    (hv : mild p n e 0 (Icc 0 T) v₀ (fun t => e • G p n e (u t) (v t)) v)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    avg (v t) = avg v₀ - e * t := by
  rw [avg_mild he ht.1 ht hv]
  have hconst : ∀ r : ℝ, avg (e • G p n e (u r) (v r)) = -e := fun r => by
    change e * avg (G p n e (u r) (v r)) = -e
    rw [avg_G]; ring
  simp_rw [hconst]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

/-! ### Local Banach contraction for `mild` solutions -/

private lemma duhamel_sub_norm_le {p : Model} {d s t δ Lip : ℝ} {f₁ f₂ : ℝ → X}
    (hd : 0 ≤ d) (hst : s ≤ t) (htδ : t - s ≤ δ) (hLip : 0 ≤ Lip)
    (hi₁ : IntervalIntegrable (fun r => heat p (d * (t - r)) (f₁ r)) volume s t)
    (hi₂ : IntervalIntegrable (fun r => heat p (d * (t - r)) (f₂ r)) volume s t)
    {D : ℝ} (hD : 0 ≤ D)
    (hdiff : ∀ r ∈ Ioc s t, ‖f₁ r - f₂ r‖ ≤ Lip * D) :
    ‖(∫ r in s..t, heat p (d * (t - r)) (f₁ r)) -
     (∫ r in s..t, heat p (d * (t - r)) (f₂ r))‖ ≤ δ * Lip * D := by
  rw [← intervalIntegral.integral_sub hi₁ hi₂]
  calc ‖∫ r in s..t, (heat p (d * (t - r)) (f₁ r) - heat p (d * (t - r)) (f₂ r))‖
      ≤ ∫ _r in s..t, Lip * D := by
        refine intervalIntegral.norm_integral_le_of_norm_le hst (ae_of_all _ fun r hr => ?_)
          (Continuous.intervalIntegrable continuous_const _ _)
        have hsub : heat p (d * (t - r)) (f₁ r) - heat p (d * (t - r)) (f₂ r) =
            heat p (d * (t - r)) (f₁ r - f₂ r) := by
          rw [← heatCLM_eq_heat p _ (mul_nonneg hd (sub_nonneg.mpr hr.2)),
            ← heatCLM_eq_heat p _ (mul_nonneg hd (sub_nonneg.mpr hr.2)), ← map_sub, heatCLM_eq_heat]
        rw [hsub]
        exact (norm_heat_le p (mul_nonneg hd (sub_nonneg.mpr hr.2)) _).trans (hdiff r hr)
    _ = Lip * D * (t - s) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ δ * Lip * D := by nlinarith [mul_nonneg hLip hD]

private lemma duhamel_norm_le {p : Model} {d s t δ M : ℝ} {f : ℝ → X}
    (hd : 0 ≤ d) (hst : s ≤ t) (htδ : t - s ≤ δ) (hM : 0 ≤ M)
    (hbd : ∀ r ∈ Ioc s t, ‖f r‖ ≤ M) :
    ‖∫ r in s..t, heat p (d * (t - r)) (f r)‖ ≤ δ * M := by
  calc ‖∫ r in s..t, heat p (d * (t - r)) (f r)‖
      ≤ ∫ _r in s..t, M := by
        refine intervalIntegral.norm_integral_le_of_norm_le hst (ae_of_all _ fun r hr => ?_)
          (Continuous.intervalIntegrable continuous_const _ _)
        exact (norm_heat_le p (mul_nonneg hd (sub_nonneg.mpr hr.2)) _).trans (hbd r hr)
    _ = M * (t - s) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ δ * M := by nlinarith

private def picardStep (p : Model) (d s δ : ℝ) (hδ : 0 ≤ δ) (y₀ : X) (N : X → X)
    (hd : 0 ≤ d) (f : C(Icc s (s + δ), X))
    (hN_cont : ContinuousOn (fun r : ℝ => N (f (Set.projIcc s (s + δ) (by linarith) r))) (Icc s (s + δ))) :
    C(Icc s (s + δ), X) :=
  ⟨fun t => heat p (d * (t.val - s)) y₀ +
      ∫ r in s..t.val, heat p (d * (t.val - r)) (N (f (Set.projIcc s (s + δ) (by linarith) r))),
    ((FoldExit.Spectral.continuousOn_heat p y₀).comp_continuous
      (continuous_const.mul (continuous_subtype_val.sub continuous_const))
      (fun t => mul_nonneg hd (sub_nonneg.mpr t.property.1))).add
    ((continuousOn_duhamel p hd (by linarith) hN_cont).comp_continuous continuous_subtype_val
      (fun t => t.property))⟩

private lemma picard_N_cont {s δ R Lip : ℝ} {y₀ : X} {N : X → X}
    (hδ : 0 ≤ δ) (hLip : 0 ≤ Lip)
    (hN_lip : ∀ u₁ u₂, ‖u₁ - y₀‖ ≤ R → ‖u₂ - y₀‖ ≤ R → ‖N u₁ - N u₂‖ ≤ Lip * ‖u₁ - u₂‖)
    (f : C(Icc s (s + δ), X)) (hf : ∀ t : Icc s (s + δ), ‖f t - y₀‖ ≤ R) :
    ContinuousOn (fun r : ℝ => N (f (Set.projIcc s (s + δ) (by linarith) r))) (Icc s (s + δ)) := by
  have hf_cont : ContinuousOn (fun r : ℝ => f (Set.projIcc s (s + δ) (by linarith) r)) (Icc s (s + δ)) :=
    (f.continuous.comp continuous_projIcc).continuousOn
  intro r₀ hr₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ', hδ', hbd⟩ := Metric.continuousWithinAt_iff.mp (hf_cont r₀ hr₀) (ε / (Lip + 1)) (by positivity)
  refine ⟨δ', hδ', fun r hr hdist => ?_⟩
  rw [dist_eq_norm]
  have h1 := hN_lip (f (Set.projIcc s (s + δ) (by linarith) r))
    (f (Set.projIcc s (s + δ) (by linarith) r₀)) (hf _) (hf _)
  have h2 : ‖f (Set.projIcc s (s + δ) (by linarith) r) - f (Set.projIcc s (s + δ) (by linarith) r₀)‖ <
      ε / (Lip + 1) := by simpa [dist_eq_norm] using hbd hr hdist
  have h3 : (Lip + 1) * (ε / (Lip + 1)) = ε := by field_simp
  have h4 : Lip * ‖f (Set.projIcc s (s + δ) (by linarith) r) - f (Set.projIcc s (s + δ) (by linarith) r₀)‖ ≤
      (Lip + 1) * ‖f (Set.projIcc s (s + δ) (by linarith) r) - f (Set.projIcc s (s + δ) (by linarith) r₀)‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h5 : (Lip + 1) * ‖f (Set.projIcc s (s + δ) (by linarith) r) - f (Set.projIcc s (s + δ) (by linarith) r₀)‖ < ε := by
    calc _ < (Lip + 1) * (ε / (Lip + 1)) := mul_lt_mul_of_pos_left h2 (by linarith)
      _ = ε := h3
  linarith

private lemma picard_step_maps {p : Model} {d s δ R M : ℝ} {y₀ : X} {N : X → X}
    (hd : 0 ≤ d) (hδ : 0 ≤ δ) (hR : 0 < R) (hM : 0 ≤ M)
    (hN_bd : ∀ u, ‖u - y₀‖ ≤ R → ‖N u‖ ≤ M)
    (hsmall_R : ∀ t ∈ Icc s (s + δ), ‖heat p (d * (t - s)) y₀ - y₀‖ + δ * M ≤ R)
    (f : C(Icc s (s + δ), X)) (hf : ∀ t, ‖f t - y₀‖ ≤ R)
    (hNc : ContinuousOn (fun r : ℝ => N (f (Set.projIcc s (s + δ) (by linarith) r))) (Icc s (s + δ))) :
    picardStep p d s δ hδ y₀ N hd f hNc ∈ Metric.closedBall (ContinuousMap.const (Icc s (s + δ)) y₀) R := by
  haveI : Nonempty (Icc s (s + δ)) := ⟨⟨s, le_rfl, by linarith⟩⟩
  rw [Metric.mem_closedBall, ContinuousMap.dist_le hR.le]
  intro t
  rw [dist_eq_norm]
  show ‖(heat p (d * (t.val - s)) y₀ +
      ∫ r in s..t.val, heat p (d * (t.val - r)) (N (f (Set.projIcc s (s + δ) (by linarith) r)))) - y₀‖ ≤ R
  rw [add_sub_right_comm]
  have hd1 : ‖∫ r in s..t.val, heat p (d * (t.val - r))
      (N (f (Set.projIcc s (s + δ) (by linarith) r)))‖ ≤ δ * M :=
    duhamel_norm_le hd t.property.1 (by linarith [t.property.2]) hM (fun r _ => hN_bd _ (hf _))
  have htri := norm_add_le (heat p (d * (t.val - s)) y₀ - y₀)
    (∫ r in s..t.val, heat p (d * (t.val - r)) (N (f (Set.projIcc s (s + δ) (by linarith) r))))
  linarith [hsmall_R t.val t.property]

private lemma picard_step_dist {p : Model} {d s δ R Lip : ℝ} {y₀ : X} {N : X → X}
    (hd : 0 ≤ d) (hδ : 0 ≤ δ) (hLip : 0 ≤ Lip)
    (hN_lip : ∀ u₁ u₂, ‖u₁ - y₀‖ ≤ R → ‖u₂ - y₀‖ ≤ R → ‖N u₁ - N u₂‖ ≤ Lip * ‖u₁ - u₂‖)
    (hsmall_K : δ * Lip ≤ 1 / 2)
    (f₁ f₂ : C(Icc s (s + δ), X)) (hf₁ : ∀ t, ‖f₁ t - y₀‖ ≤ R) (hf₂ : ∀ t, ‖f₂ t - y₀‖ ≤ R)
    (hNc₁ : ContinuousOn (fun r : ℝ => N (f₁ (Set.projIcc s (s + δ) (by linarith) r))) (Icc s (s + δ)))
    (hNc₂ : ContinuousOn (fun r : ℝ => N (f₂ (Set.projIcc s (s + δ) (by linarith) r))) (Icc s (s + δ))) :
    dist (picardStep p d s δ hδ y₀ N hd f₁ hNc₁) (picardStep p d s δ hδ y₀ N hd f₂ hNc₂) ≤
      (1 / 2 : ℝ) * dist f₁ f₂ := by
  haveI : Nonempty (Icc s (s + δ)) := ⟨⟨s, le_rfl, by linarith⟩⟩
  rw [ContinuousMap.dist_le (by positivity)]; intro t; rw [dist_eq_norm]
  simp only [picardStep, ContinuousMap.coe_mk, add_sub_add_left_eq_sub]
  have hi₁ : IntervalIntegrable (fun r => heat p (d * (t.val - r))
      (N (f₁ (Set.projIcc s (s + δ) (by linarith) r)))) volume s t.val :=
    (continuousOn_heat_apply_pair p
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun r (hr : r ∈ Icc s t.val) => mul_nonneg hd (sub_nonneg.mpr hr.2))
      (hNc₁.mono (Icc_subset_Icc_right t.property.2))).intervalIntegrable_of_Icc t.property.1
  have hi₂ : IntervalIntegrable (fun r => heat p (d * (t.val - r))
      (N (f₂ (Set.projIcc s (s + δ) (by linarith) r)))) volume s t.val :=
    (continuousOn_heat_apply_pair p
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun r (hr : r ∈ Icc s t.val) => mul_nonneg hd (sub_nonneg.mpr hr.2))
      (hNc₂.mono (Icc_subset_Icc_right t.property.2))).intervalIntegrable_of_Icc t.property.1
  have hd1 := duhamel_sub_norm_le (p := p) (δ := δ) hd t.property.1 (by linarith [t.property.2]) hLip
    hi₁ hi₂ dist_nonneg fun r _ =>
      (hN_lip _ _ (hf₁ _) (hf₂ _)).trans
        (mul_le_mul_of_nonneg_left (by
          rw [← dist_eq_norm]
          exact ContinuousMap.dist_apply_le_dist (Set.projIcc s (s + δ) (by linarith) r)) hLip)
  exact hd1.trans (by nlinarith [dist_nonneg (x := f₁) (y := f₂)])

/-- General local existence of a `mild` solution for a locally Lipschitz nonlinearity `N`. -/
theorem mild_picard_exist {p : Model} {n : ℕ} {d s δ R Lip M : ℝ} {y₀ : X}
    {N : X → X}
    (hd : 0 ≤ d) (hδ : 0 < δ) (hR : 0 < R) (hLip : 0 ≤ Lip) (hM : 0 ≤ M)
    (hproj_y₀ : proj n y₀ = y₀)
    (hproj_N : ∀ u, proj n (N u) = N u)
    (hN_lip : ∀ u₁ u₂, ‖u₁ - y₀‖ ≤ R → ‖u₂ - y₀‖ ≤ R → ‖N u₁ - N u₂‖ ≤ Lip * ‖u₁ - u₂‖)
    (hN_bd : ∀ u, ‖u - y₀‖ ≤ R → ‖N u‖ ≤ M)
    (hsmall_R : ∀ t ∈ Icc s (s + δ), ‖heat p (d * (t - s)) y₀ - y₀‖ + δ * M ≤ R)
    (hsmall_K : δ * Lip ≤ 1 / 2) :
    ∃ y : ℝ → X, mild p n d s (Icc s (s + δ)) y₀ (fun t => N (y t)) y ∧
      ∀ t ∈ Icc s (s + δ), ‖y t - y₀‖ ≤ R := by
  haveI : Nonempty (Icc s (s + δ)) := ⟨⟨s, le_rfl, by linarith⟩⟩
  haveI : CompactSpace (Icc s (s + δ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let clamp : ℝ → Icc s (s + δ) := Set.projIcc s (s + δ) (by linarith)
  let B := Metric.closedBall (ContinuousMap.const (Icc s (s + δ)) y₀) R
  haveI : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have hmem_ball : ∀ (f : C(Icc s (s + δ), X)), f ∈ B → ∀ t : Icc s (s + δ), ‖f t - y₀‖ ≤ R :=
    fun f hf t => by
      rw [Metric.mem_closedBall, ContinuousMap.dist_le hR.le] at hf
      simpa [dist_eq_norm] using hf t
  let Φ : B → B := fun f =>
    ⟨picardStep p d s δ hδ.le y₀ N hd f.val (picard_N_cont hδ.le hLip hN_lip f.val (hmem_ball f.val f.property)),
      picard_step_maps hd hδ.le hR hM hN_bd hsmall_R f.val (hmem_ball f.val f.property) _⟩
  have hcontr : ContractingWith (1 / 2 : NNReal) Φ :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f₁ f₂ =>
      picard_step_dist hd hδ.le hLip hN_lip hsmall_K f₁.val f₂.val
        (hmem_ball f₁.val f₁.property) (hmem_ball f₂.val f₂.property)
        (picard_N_cont hδ.le hLip hN_lip f₁.val (hmem_ball f₁.val f₁.property))
        (picard_N_cont hδ.le hLip hN_lip f₂.val (hmem_ball f₂.val f₂.property))⟩
  let f₀ : B := ⟨ContinuousMap.const (Icc s (s + δ)) y₀, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨fstar, hfix, _, _⟩ := hcontr.exists_fixedPoint f₀ (edist_ne_top _ _)
  refine ⟨fun t => fstar.val (clamp t), ⟨?_, ?_, ?_⟩, fun t _ => hmem_ball fstar.val fstar.property (clamp t)⟩
  · have h := congr_arg (fun g : B => g.val ⟨s, le_rfl, by linarith⟩) hfix
    have hcl : clamp s = ⟨s, le_rfl, by linarith⟩ := Set.projIcc_of_mem (by linarith) ⟨le_rfl, by linarith⟩
    dsimp only; rw [hcl, ← h]; simp [Φ, picardStep, heat_zero]
  · exact (fstar.val.continuous.comp continuous_projIcc).continuousOn
  · intro t ht
    have h := congr_arg (fun g : B => g.val ⟨t, ht⟩) hfix
    have hcl : clamp t = ⟨t, ht⟩ := Set.projIcc_of_mem (by linarith) ht
    have hy_eq : fstar.val (clamp t) = heat p (d * (t - s)) y₀ +
        ∫ r in s..t, heat p (d * (t - r)) (N (fstar.val (clamp r))) := by
      rw [hcl, ← h]; simp [Φ, picardStep, clamp]
    have hint : IntervalIntegrable (fun r => heat p (d * (t - r)) (N (fstar.val (clamp r)))) volume s t :=
      (continuousOn_heat_apply_pair p
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun r (hr : r ∈ Icc s t) => mul_nonneg hd (sub_nonneg.mpr hr.2))
        ((picard_N_cont hδ.le hLip hN_lip fstar.val (hmem_ball fstar.val fstar.property)).mono
          (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    refine ⟨?_, hint, hy_eq⟩
    dsimp only
    rw [hy_eq, ← projCLM_eq_proj, map_add, projCLM_eq_proj, projCLM_eq_proj,
      ← heat_proj_comm p n (mul_nonneg hd (sub_nonneg.mpr ht.1)), hproj_y₀]
    congr 1
    rw [← projCLM_eq_proj, ← (projCLM n).intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
    rw [uIoc_of_le ht.1] at hr
    rw [projCLM_eq_proj, ← heat_proj_comm p n (mul_nonneg hd (sub_nonneg.mpr hr.2)), hproj_N]

/-- Parabolic smoothing of the heat semigroup in `normS` (from `heat_smooth_all_shift`). -/
theorem normS_heat_smooth {r : ℝ} (hr : 0 ≤ r) :
    ∃ C > (0 : ℝ), ∀ (p : Model) (s : ℝ), 0 < s → ∀ (α : ℝ) (u : X),
      Summable (fun j : ℕ => q p j ^ (α - 1) * (u j) ^ 2) →
      Summable (fun j : ℕ => q p j ^ (α + r - 1) * (heat p s u j) ^ 2) ∧
      normS p (α + r) (heat p s u) ≤ C * (1 + s ^ (-(r / 2))) * normS p α u := by
  obtain ⟨C, hC, hbd⟩ := q_rpow_mul_exp_le hr (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨C, hC, fun p s hs α u hu => ?_⟩
  let w : X := bundle fun j => q p j ^ ((α - 1) / 2) * u j
  have hw_mem : Memℓp (fun j => q p j ^ ((α - 1) / 2) * u j) 2 := by
    rw [memℓp_two_iff_summable]
    refine hu.congr fun j => ?_
    rw [mul_pow, ← Real.rpow_mul_natCast (q_pos p j).le]
    have heq : (α - 1) / 2 * ((2 : ℕ) : ℝ) = α - 1 := by norm_num
    rw [heq]
  have hw_norm : ‖bundle fun j => q p j ^ ((α - 1) / 2) * u j‖ = normS p α u := by
    have hsq : ‖bundle fun j => q p j ^ ((α - 1) / 2) * u j‖ ^ 2 =
        ∑' j : ℕ, q p j ^ (α - 1) * (u j) ^ 2 := by
      rw [norm_sq_eq_tsum]; refine tsum_congr fun j => ?_
      rw [bundle_apply_of_mem hw_mem j, mul_pow, ← Real.rpow_mul_natCast (q_pos p j).le]
      have heq : (α - 1) / 2 * ((2 : ℕ) : ℝ) = α - 1 := by norm_num
      rw [heq]
    unfold normS; rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hcoef_le : ∀ j : ℕ, |q p j ^ (r / 2) * Real.exp (-μ p j * s) *
      (q p j ^ ((α - 1) / 2) * u j)| ≤
      C * (1 + s ^ (-(r / 2))) * |(bundle fun j => q p j ^ ((α - 1) / 2) * u j) j| := fun j => by
    rw [bundle_apply_of_mem hw_mem j, abs_mul,
      abs_of_pos (mul_pos (q_rpow_pos p j _) (Real.exp_pos _))]
    refine mul_le_mul_of_nonneg_right ((hbd p j s hs).trans ?_) (abs_nonneg _)
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [mu_nonneg p j]))
  have hmem_y : Memℓp (fun j => q p j ^ (r / 2) * Real.exp (-μ p j * s) *
      (q p j ^ ((α - 1) / 2) * u j)) 2 :=
    memℓp_of_le_mul (by positivity) hcoef_le
  have hy_bd : ‖bundle fun j => q p j ^ (r / 2) * Real.exp (-μ p j * s) *
      (q p j ^ ((α - 1) / 2) * u j)‖ ≤
      C * (1 + s ^ (-(r / 2))) * ‖bundle fun j => q p j ^ ((α - 1) / 2) * u j‖ :=
    norm_bundle_le_of_le_mul (by positivity) hcoef_le
  have hterm_eq : ∀ j : ℕ,
      ((bundle fun j => q p j ^ (r / 2) * Real.exp (-μ p j * s) *
        (q p j ^ ((α - 1) / 2) * u j)) j) ^ 2 =
      q p j ^ (α + r - 1) * (heat p s u j) ^ 2 := fun j => by
    rw [bundle_apply_of_mem hmem_y j, heat_apply p s hs.le, mul_pow, mul_pow, mul_pow,
      ← Real.rpow_mul_natCast (q_pos p j).le, ← Real.rpow_mul_natCast (q_pos p j).le]
    have hq : q p j ^ (r / 2 * ((2 : ℕ) : ℝ)) * q p j ^ ((α - 1) / 2 * ((2 : ℕ) : ℝ)) =
        q p j ^ (α + r - 1) := by
      rw [← Real.rpow_add (q_pos p j)]; congr 1; norm_num; ring
    calc q p j ^ (r / 2 * ((2 : ℕ) : ℝ)) * Real.exp (-μ p j * s) ^ 2 *
          (q p j ^ ((α - 1) / 2 * ((2 : ℕ) : ℝ)) * u j ^ 2)
        = (q p j ^ (r / 2 * ((2 : ℕ) : ℝ)) * q p j ^ ((α - 1) / 2 * ((2 : ℕ) : ℝ))) *
          (Real.exp (-μ p j * s) ^ 2 * u j ^ 2) := by ring
      _ = q p j ^ (α + r - 1) * (Real.exp (-μ p j * s) * u j) ^ 2 := by rw [hq, mul_pow]
  refine ⟨(summable_sq _).congr hterm_eq, ?_⟩
  have heq_norm : normS p (α + r) (heat p s u) =
      ‖bundle fun j => q p j ^ (r / 2) * Real.exp (-μ p j * s) *
        (q p j ^ ((α - 1) / 2) * u j)‖ := by
    unfold normS; rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_tsum]
    exact congrArg Real.sqrt (tsum_congr fun j => (hterm_eq j).symm)
  rw [heq_norm, ← hw_norm]; exact hy_bd

end FoldExit.PDE
