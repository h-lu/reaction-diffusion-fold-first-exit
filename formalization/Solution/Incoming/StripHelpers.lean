module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.BridgeCore
public import Solution.Spectral.Bridge
public import Solution.PDE.Mild
public import Solution.Geometry.Graph
public import Solution.Geometry.FoldChart
public import Solution.Incoming.CoupledPDE
public import Solution.Incoming.CoupledCont
import all Mathlib.Basic.Real.Basic

public section

/-! # Shared ODE / Duhamel / Calculus Helpers for Section 4.1–4.3

Rank-uniform (`n : ℕ`, including PDE `n = 0`):
- `value_sub'`: `value p (u - v) x = value p u x - value p v x`
- `contOn_of_lip2`: joint-Lipschitz composition preserves `ContinuousOn`
- `int_exp_neg_le`: `∫ s in 0..t, exp(-α s) ≤ 1 / α`
- `hasDerivAt_coord_mild`: coordinatewise `HasDerivAt` for `mild p n 1`
- `duhamel_of_hasDerivAt_lap_bounded`: bounded measurable forcing → Duhamel formula
- `mild_of_hasDerivAt_lap`: continuous forcing → `mild p n 1`
- `mild_extend_left_zero`, `mild_sub`
- `norm_fderiv_le_of_local_lip`
- `abs_avg_F_sub_le`: `|avg (F^0(u₁, v) - F^0(u₂, v))| ≤ (μ₁ / 8) * ‖u₁ - u₂‖`
- `abs_low_le_sqrt`, `low_approx_neg_sqrt`: `g.low v = -√(avg v) + O(avg v + ‖Q v‖ / √(avg v))`
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff NNReal

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

lemma value_sub' {p : Model} (hL : 0 < p.L) (u v : X) (x : ℝ) :
    value p (u - v) x = value p u x - value p v x := by
  rw [sub_eq_add_neg, value_add hL, ← neg_one_smul ℝ v, value_smul]; ring

lemma contOn_of_lip2 {f : X → X → X} {u v : ℝ → X} {I : Set ℝ} {L : ℝ} (hL : 0 < L)
    (hu : ContinuousOn u I) (hv : ContinuousOn v I)
    (hlip : ∀ r ∈ I, ∀ s ∈ I, ‖f (u r) (v r) - f (u s) (v s)‖ ≤ L * max ‖u r - u s‖ ‖v r - v s‖) :
    ContinuousOn (fun r => f (u r) (v r)) I := fun r hr => by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hu r hr) (ε / L) (div_pos hε hL)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hv r hr) (ε / L) (div_pos hε hL)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hd => ?_⟩
  rw [dist_eq_norm]
  exact (hlip s hs r hr).trans_lt ((mul_lt_mul_of_pos_left
    (max_lt (by simpa [dist_eq_norm] using hb₁ hs (lt_of_lt_of_le hd (min_le_left _ _)))
      (by simpa [dist_eq_norm] using hb₂ hs (lt_of_lt_of_le hd (min_le_right _ _)))) hL).trans_eq
    (mul_div_cancel₀ _ hL.ne'))

lemma int_exp_neg_le {α t : ℝ} (hα : 0 < α) :
    ∫ s in (0 : ℝ)..t, Real.exp (-α * s) ≤ 1 / α := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun x => -Real.exp (-α * x) / α) (Real.exp (-α * s)) s :=
    fun s _ => ((((hasDerivAt_id s).const_mul (-α)).exp).neg.div_const α).congr_deriv
      (by simp only [id_eq]; field_simp [hα.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero, sub_eq_add_neg, neg_div, neg_neg]
  linarith [show 0 ≤ Real.exp (-α * t) / α by positivity]

lemma continuous_heat_max (p : Model) : Continuous (fun q : ℝ × X => heat p (max q.1 0) q.2) :=
  continuousOn_univ.mp (continuousOn_heat_apply_pair p (s := fun q : ℝ × X => max q.1 0) (u := Prod.snd)
    (continuous_fst.max continuous_const).continuousOn (fun _ _ => le_max_right _ _) continuous_snd.continuousOn)

/-- Coordinatewise `HasDerivAt` for any `mild p n 1 s (Icc s T) y₀ b y` with continuous forcing `b`. -/
lemma hasDerivAt_coord_mild {p : Model} {n : ℕ} {s T t : ℝ} {y₀ : X} {b y : ℝ → X}
    (hm : mild p n 1 s (Icc s T) y₀ b y)
    (hb_c : ContinuousOn b (Icc s T))
    (ht : t ∈ Ioo s T) (j : ℕ) :
    HasDerivAt (fun r => y r j) (-μ p j * y t j + b t j) t := by
  let ψ : ℝ → ℝ := fun τ => Real.exp (μ p j * τ) * b τ j
  have hψ_c : ContinuousOn ψ (Icc s T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((coordCLM j).continuous.comp_continuousOn hb_c)
  let φ : ℝ → ℝ := fun r => Real.exp (-μ p j * r) * (Real.exp (μ p j * s) * y₀ j + ∫ τ in s..r, ψ τ)
  have hφ_eq : ∀ r ∈ Icc s T, y r j = φ r := fun r hr => by
    obtain ⟨_, hi, heq⟩ := hm.2.2 r hr
    have hrj := congrArg (coordCLM j) heq
    have hcomm : (∫ τ in s..r, heat p (1 * (r - τ)) (b τ)) j =
        ∫ τ in s..r, (heat p (1 * (r - τ)) (b τ)) j := ((coordCLM j).intervalIntegral_comp_comm hi).symm
    change y r j = (heat p (1 * (r - s)) y₀) j + (∫ τ in s..r, heat p (1 * (r - τ)) (b τ)) j at hrj
    rw [hrj, heat_apply p (1 * (r - s)) (by linarith [hr.1]), one_mul, hcomm]
    dsimp only [φ]
    rw [mul_add, ← mul_assoc, ← Real.exp_add, show -μ p j * r + μ p j * s = -μ p j * (r - s) by ring,
      ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hr.1] at hτ
    rw [heat_apply p (1 * (r - τ)) (by linarith [hτ.2]), one_mul]
    dsimp only [ψ]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hI_d : HasDerivAt (fun r => ∫ τ in s..r, ψ τ) (ψ t) t := by
    have h_ii : IntervalIntegrable ψ volume s t :=
      (hψ_c.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hct : ContinuousAt ψ t := hψ_c.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hsm : StronglyMeasurableAtFilter ψ (𝓝 t) volume :=
      (hψ_c.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t |> fun ⟨U, hU, hUm⟩ =>
        ⟨U, by rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)] at hU, hUm⟩)
    exact intervalIntegral.integral_hasDerivAt_right h_ii hsm hct
  have he_d : HasDerivAt (fun r : ℝ => Real.exp (-μ p j * r)) (-μ p j * Real.exp (-μ p j * t)) t :=
    (((hasDerivAt_id t).const_mul (-μ p j)).exp).congr_deriv (by simp only [id_eq]; ring)
  have hφ_d : HasDerivAt φ (-μ p j * φ t + b t j) t := by
    refine (he_d.mul (hI_d.const_add (Real.exp (μ p j * s) * y₀ j))).congr_deriv ?_
    dsimp only [φ, ψ]
    have hcancel : Real.exp (-μ p j * t) * Real.exp (μ p j * t) = 1 := by
      rw [← Real.exp_add, show -μ p j * t + μ p j * t = 0 by ring, Real.exp_zero]
    have : Real.exp (-μ p j * t) * (Real.exp (μ p j * t) * b t j) = b t j := by
      rw [← mul_assoc, hcancel, one_mul]
    linarith
  rw [← hφ_eq t ⟨ht.1.le, ht.2.le⟩] at hφ_d
  exact hφ_d.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hφ_eq)

/-- Coordinatewise strong ODE `y_t = Δ y + f` on `(s, T)` with bounded measurable forcing `f`
satisfies the Duhamel identity on `[s, T]`. -/
lemma duhamel_of_hasDerivAt_lap_bounded {p : Model} {s T M : ℝ} {y f : ℝ → X}
    (hy_c : ContinuousOn y (Icc s T))
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc s T)))
    (hf_bd : ∀ r ∈ Icc s T, ‖f r‖ ≤ M)
    (hderiv : ∀ t ∈ Ioo s T, ∀ j : ℕ,
      HasDerivAt (fun r => y r j) (-μ p j * y t j + f t j) t) :
    ∀ t ∈ Icc s T,
      y t = heat p (t - s) (y s) + ∫ r in s..t, heat p (t - r) (f r) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · simp [heat_zero]
  · have hpair : AEStronglyMeasurable (fun r : ℝ => (t - r, f r)) (volume.restrict (Ioc s t)) :=
      (continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
        (hf_meas.mono_measure (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl))
    have hsub_meas : AEStronglyMeasurable (fun r => heat p (t - r) (f r)) (volume.restrict (Ioc s t)) :=
      ((continuous_heat_max p).comp_aestronglyMeasurable hpair).congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => by
          dsimp only [Function.comp_apply]; rw [max_eq_left (sub_nonneg.mpr hr.2)])
    have hi : IntervalIntegrable (fun r => heat p (t - r) (f r)) volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le]
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono' hsub_meas ?_
      exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
        (norm_heat_le p (sub_nonneg.mpr hr.2) _).trans (hf_bd r ⟨hr.1.le, hr.2.trans ht.2⟩)
    ext j
    have hcomm : (∫ r in s..t, heat p (t - r) (f r)) j = ∫ r in s..t, (heat p (t - r) (f r)) j :=
      ((coordCLM j).intervalIntegral_comp_comm hi).symm
    have hRHS : (heat p (t - s) (y s) + ∫ r in s..t, heat p (t - r) (f r)) j =
        Real.exp (-μ p j * (t - s)) * y s j + ∫ r in s..t, Real.exp (-μ p j * (t - r)) * f r j := by
      rw [lp.coeFn_add, Pi.add_apply, heat_apply p (t - s) (sub_nonneg.mpr hlt.le), hcomm]
      congr 1; refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hlt.le] at hr; exact heat_apply p (t - r) (sub_nonneg.mpr hr.2) (f r) j
    rw [hRHS]
    let φ : ℝ → ℝ := fun r => Real.exp (-μ p j * (t - r)) * y r j
    let φ' : ℝ → ℝ := fun r => Real.exp (-μ p j * (t - r)) * f r j
    have hφ_c : ContinuousOn φ (Icc s t) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
        ((coordCLM j).continuous.comp_continuousOn (hy_c.mono (Icc_subset_Icc_right ht.2)))
    have hφ_d : ∀ r ∈ Ioo s t, HasDerivAt φ (φ' r) r := fun r hr => by
      have harg : HasDerivAt (fun x : ℝ => -μ p j * (t - x)) (μ p j) r := by
        simpa using ((hasDerivAt_const r t).sub (hasDerivAt_id r)).const_mul (-μ p j)
      exact (harg.exp.mul (hderiv r ⟨hr.1, lt_of_lt_of_le hr.2 ht.2⟩ j)).congr_deriv (by dsimp only [φ']; ring)
    have hφ'_ii : IntervalIntegrable φ' volume s t := by
      have hj : IntegrableOn (fun r => coordCLM j (heat p (t - r) (f r))) (Ioc s t) volume :=
        (coordCLM j).integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp hi)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr
        (hj.congr_fun (fun r hr => heat_apply p (t - r) (sub_nonneg.mpr hr.2) (f r) j) measurableSet_Ioc)
    have hftc : ∫ r in s..t, φ' r = φ t - φ s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hφ_c hφ_d hφ'_ii
    have hφt : φ t = y t j := by simp [φ]
    have hφs : φ s = Real.exp (-μ p j * (t - s)) * y s j := rfl
    linarith [hftc, hφt, hφs]

/-- Convert a coordinatewise strong solution `y_t = Δ y + f` on `(s, T)` with `y, f` continuous
on `[s, T]` into `mild p n 1 s (Icc s T) (y s) f y`. -/
theorem mild_of_hasDerivAt_lap {p : Model} {n : ℕ} {s T : ℝ} {y f : ℝ → X}
    (hsT : s ≤ T) (hy_c : ContinuousOn y (Icc s T)) (hf_c : ContinuousOn f (Icc s T))
    (hy_p : ∀ t ∈ Icc s T, proj n (y t) = y t)
    (hderiv : ∀ t ∈ Ioo s T, ∀ j : ℕ,
      HasDerivAt (fun r => y r j) (-μ p j * y t j + f t j) t) :
    mild p n 1 s (Icc s T) (y s) f y := by
  obtain ⟨r₀, _, hr₀⟩ := (isCompact_Icc (a := s) (b := T)).exists_isMaxOn (nonempty_Icc.mpr hsT) hf_c.norm
  have hduh := duhamel_of_hasDerivAt_lap_bounded hy_c
    (hf_c.aestronglyMeasurable measurableSet_Icc) hr₀ hderiv
  refine ⟨rfl, hy_c, fun t ht => ?_⟩
  have hk_c : ContinuousOn (fun r => heat p (1 * (t - r)) (f r)) (Icc s t) :=
    continuousOn_heat_apply_pair p (s := fun r => 1 * (t - r)) (u := f)
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun r hr => by linarith [hr.2]) (hf_c.mono (Icc_subset_Icc_right ht.2))
  exact ⟨hy_p t ht, hk_c.intervalIntegrable_of_Icc ht.1, by simpa only [one_mul] using hduh t ht⟩

/-- Local Lipschitz bound gives operator norm bound on `fderiv`. -/
lemma norm_fderiv_le_of_local_lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {K : ℝ} (hK : 0 ≤ K)
    (hd : DifferentiableAt ℝ f x)
    (hlip : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ K * ‖y - x‖) :
    ‖fderiv ℝ f x‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hlt_ev : ∀ ε > 0, ‖fderiv ℝ f x v‖ ≤ (K + ε) * ‖v‖ := fun ε hε => by
      have ho := hd.hasFDerivAt.isLittleO.bound hε
      have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
        have hc : Continuous (fun t : ℝ => x + t • v) := continuous_const.add (continuous_id.smul continuous_const)
        have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa only [zero_smul, add_zero] using h0
      obtain ⟨t, ⟨h1, h2⟩, htp⟩ := ((ht.eventually (ho.and hlip)).and self_mem_nhdsWithin).exists
      rw [show x + t • v - x = t • v from add_sub_cancel_left x _, map_smul, norm_smul,
        Real.norm_eq_abs, abs_of_pos htp] at h1
      rw [show x + t • v - x = t • v from add_sub_cancel_left x _, norm_smul,
        Real.norm_eq_abs, abs_of_pos htp] at h2
      have htri : t * ‖fderiv ℝ f x v‖ ≤ (K + ε) * (t * ‖v‖) := by
        have hs := norm_sub_le (f (x + t • v) - f x) (f (x + t • v) - f x - t • fderiv ℝ f x v)
        rw [show f (x + t • v) - f x - (f (x + t • v) - f x - t • fderiv ℝ f x v) = t • fderiv ℝ f x v by abel,
          norm_smul, Real.norm_eq_abs, abs_of_pos htp] at hs
        linarith
      exact le_of_mul_le_mul_left (htri.trans_eq (by ring)) htp
    exact le_of_forall_pos_le_add fun ε hε => by
      have := hlt_ev (ε / ‖v‖) (div_pos hε (norm_pos_iff.mpr hv))
      rwa [add_mul, div_mul_cancel₀ _ (norm_pos_iff.mpr hv).ne'] at this

/-- Pull `mild p n 1` down from `[δ, T]` to `[0, T]` when `y` and `f` are continuous on `[0, T]`. -/
lemma mild_extend_left_zero {p : Model} {n : ℕ} {T : ℝ} {y f : ℝ → X}
    (hT : 0 < T) (hy_c : ContinuousOn y (Icc 0 T)) (hf_c : ContinuousOn f (Icc 0 T))
    (hm : ∀ δ ∈ Ioo 0 T, mild p n 1 δ (Icc δ T) (y δ) f y) :
    mild p n 1 0 (Icc 0 T) (y 0) f y := by
  refine ⟨rfl, hy_c, fun t ht => ?_⟩
  have hk_c : ContinuousOn (fun r => heat p (1 * (t - r)) (f r)) (Icc 0 t) :=
    continuousOn_heat_apply_pair p (s := fun r => 1 * (t - r)) (u := f)
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun r hr => by linarith [hr.2]) (hf_c.mono (Icc_subset_Icc_right ht.2))
  have hi : IntervalIntegrable (fun r => heat p (1 * (t - r)) (f r)) volume 0 t :=
    hk_c.intervalIntegrable_of_Icc ht.1
  have hsub_id : ∀ {c : ℝ}, 0 < c → Tendsto id (𝓝[>] 0) (𝓝[Icc 0 c] 0) := fun {c} hc =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_id.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsGT hc] with δ hδ; exact ⟨hδ.1.le, hδ.2.le⟩)
  rcases eq_or_lt_of_le ht.1 with rfl | htp
  · refine ⟨?_, hi, by simp [heat_zero]⟩
    have hy_lim : Tendsto y (𝓝[>] 0) (𝓝 (y 0)) :=
      (hy_c 0 (left_mem_Icc.mpr hT.le)).tendsto.comp (hsub_id hT)
    have hpr_lim : Tendsto (fun δ => proj n (y δ)) (𝓝[>] 0) (𝓝 (proj n (y 0))) := by
      simpa [Function.comp_def, projCLM_eq_proj] using
        (projCLM n).continuous.continuousAt.tendsto.comp hy_lim
    exact tendsto_nhds_unique (hpr_lim.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hT] with δ hδ
      exact ((hm δ hδ).2.2 δ (left_mem_Icc.mpr hδ.2.le)).1)) hy_lim
  · refine ⟨((hm (t / 2) ⟨half_pos htp, (half_lt_self htp).trans_le ht.2⟩).2.2 t
      ⟨(half_lt_self htp).le, ht.2⟩).1, hi, ?_⟩
    have h1 : Tendsto (fun δ : ℝ => heat p (1 * (t - δ)) (y δ)) (𝓝[>] 0)
        (𝓝 (heat p (1 * (t - 0)) (y 0))) :=
      ((continuousOn_heat_apply_pair p (s := fun δ => 1 * (t - δ)) (u := y)
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun δ hr => by linarith [hr.2]) (hy_c.mono (Icc_subset_Icc_right ht.2)))
        0 (left_mem_Icc.mpr htp.le)).tendsto.comp (hsub_id htp)
    have h2 : Tendsto (fun δ : ℝ => ∫ r in δ..t, heat p (1 * (t - r)) (f r)) (𝓝[>] 0)
        (𝓝 (∫ r in (0 : ℝ)..t, heat p (1 * (t - r)) (f r))) := by
      have hprim : ContinuousOn (fun δ : ℝ => ∫ r in (0 : ℝ)..δ, heat p (1 * (t - r)) (f r)) (Icc 0 t) := by
        have hio : IntegrableOn (fun r => heat p (1 * (t - r)) (f r)) (uIcc (0 : ℝ) t) volume := by
          rw [uIcc_of_le htp.le]; exact hk_c.integrableOn_Icc
        simpa [uIcc_of_le htp.le] using intervalIntegral.continuousOn_primitive_interval hio
      have hsplit : ContinuousOn (fun δ : ℝ => (∫ r in (0 : ℝ)..t, heat p (1 * (t - r)) (f r)) -
          ∫ r in (0 : ℝ)..δ, heat p (1 * (t - r)) (f r)) (Icc 0 t) := continuousOn_const.sub hprim
      have hlim := (hsplit 0 (left_mem_Icc.mpr htp.le)).tendsto.comp (hsub_id htp)
      simp only [intervalIntegral.integral_same, sub_zero] at hlim
      exact hlim.congr' (by
        filter_upwards [Ioo_mem_nhdsGT htp] with δ hδ
        have h1 := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le htp.le]; exact ⟨hδ.1.le, hδ.2.le⟩))
        have h2 := hi.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le htp.le]; exact ⟨hδ.1.le, hδ.2.le⟩) right_mem_uIcc)
        exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)).symm)
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (h1.add h2)
    filter_upwards [Ioo_mem_nhdsGT htp] with δ hδ
    exact ((hm δ ⟨hδ.1, lt_of_lt_of_le hδ.2 ht.2⟩).2.2 t ⟨hδ.2.le, ht.2⟩).2.2

/-- Subtract two `mild p n 1` solutions on `[0, T]`. -/
lemma mild_sub {p : Model} {n : ℕ} {T : ℝ} {u₀ v₀ : X} {f g u v : ℝ → X}
    (hu : mild p n 1 0 (Icc 0 T) u₀ f u) (hv : mild p n 1 0 (Icc 0 T) v₀ g v) :
    mild p n 1 0 (Icc 0 T) (u₀ - v₀) (fun r => f r - g r) (fun r => u r - v r) := by
  refine ⟨by simp [hu.1, hv.1], hu.2.1.sub hv.2.1, fun t ht => ?_⟩
  obtain ⟨hpu, hiu, hequ⟩ := hu.2.2 t ht
  obtain ⟨hpv, hiv, heqv⟩ := hv.2.2 t ht
  have hsub_pt : ∀ r ∈ uIcc (0 : ℝ) t,
      heat p (1 * (t - r)) (f r) - heat p (1 * (t - r)) (g r) = heat p (1 * (t - r)) (f r - g r) := by
    intro r hr; rw [uIcc_of_le ht.1] at hr
    have ht0 : 0 ≤ 1 * (t - r) := by linarith [hr.2]
    rw [← heatCLM_eq_heat p _ ht0, ← heatCLM_eq_heat p _ ht0, ← heatCLM_eq_heat p _ ht0, ← map_sub]
  refine ⟨by rw [← projCLM_eq_proj, map_sub, projCLM_eq_proj, projCLM_eq_proj, hpu, hpv],
    (hiu.sub hiv).congr (fun r hr => hsub_pt r (uIoc_subset_uIcc hr)), ?_⟩
  change u t - v t = _
  have ht0 : 0 ≤ 1 * (t - 0) := by linarith [ht.1]
  have hhd : heat p (1 * (t - 0)) (u₀ - v₀) = heat p (1 * (t - 0)) u₀ - heat p (1 * (t - 0)) v₀ := by
    rw [← heatCLM_eq_heat p _ ht0, ← heatCLM_eq_heat p _ ht0, ← heatCLM_eq_heat p _ ht0, map_sub]
  have hsub : (∫ r in (0 : ℝ)..t, heat p (1 * (t - r)) (f r)) -
      ∫ r in (0 : ℝ)..t, heat p (1 * (t - r)) (g r) =
      ∫ r in (0 : ℝ)..t, heat p (1 * (t - r)) (f r - g r) := by
    rw [← intervalIntegral.integral_sub hiu hiv]; exact intervalIntegral.integral_congr hsub_pt
  rw [hequ, heqv, hhd, ← hsub]; abel

/-- Mean Lipschitz bound `|avg (F^0(u₁, v) - F^0(u₂, v))| ≤ (μ₁ / 8) * ‖u₁ - u₂‖`. -/
lemma abs_avg_F_sub_le {p : Model} (ip : IncomingParams p) (n : ℕ)
    {u₁ u₂ v : X} (hu₁ : ‖u₁‖ < ip.R_inc) (hu₂ : ‖u₂‖ < ip.R_inc) (hv : ‖v‖ < ip.R_inc) :
    |avg (F p n 0 u₁ v - F p n 0 u₂ v)| ≤ (μ p 1 / 8) * ‖u₁ - u₂‖ := by
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  have hval_in : ∀ (w : X), ‖w‖ < ip.R_inc → ∀ x, |value p w x| ≤ ip.R_val := fun w hw x => by
    have hμ1 : 0 ≤ (μ p 1)⁻¹ := inv_nonneg.mpr (mu_pos hL one_pos).le
    have hC : Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) ≤
        Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) := by
      have hs : 0 ≤ Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) := by positivity
      calc _ = 1 * (Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)) := (one_mul _).symm
        _ ≤ (1 + (μ p 1)⁻¹) * (Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)) :=
            mul_le_mul_of_nonneg_right (by linarith) hs
        _ = _ := by ring
    exact (value_abs_le hL w x).trans ((mul_le_mul_of_nonneg_right hC (norm_nonneg w)).trans
      ((mul_le_mul_of_nonneg_left hw.le (by positivity)).trans ip.hR_val_cover.le))
  have hs1 := ip.hsafe_ball 0 ⟨le_rfl, ip.he_safe_pos.le⟩ u₁ v hu₁ hv
  have hs2 := ip.hsafe_ball 0 ⟨le_rfl, ip.he_safe_pos.le⟩ u₂ v hu₂ hv
  have hn0 : n = 0 ∨ 0 < n := by by_cases h : n = 0; exact Or.inl h; exact Or.inr (Nat.pos_of_ne_zero h)
  have hc_f : ∀ w : X, ‖w‖ < ip.R_inc →
      ContinuousOn (fun x => p.f (value p w x, value p v x, 0)) (domK p) := fun w hw x hx => by
    have hsw := ip.hsafe_ball 0 ⟨le_rfl, ip.he_safe_pos.le⟩ w v hw hv
    have hr : ContDiffAt ℝ ∞ p.f (value p w x, value p v x, 0) :=
      ((contDiffAt_fst.pow 2).sub (contDiffAt_fst.comp (value p w x, value p v x, (0 : ℝ)) contDiffAt_snd)).add (hsw.1 x hx).1
    exact (ContinuousAt.comp (g := p.f) (f := fun s => (value p w s, value p v s, (0 : ℝ)))
      hr.continuousAt ((continuous_value hL w).continuousAt.prodMk
        ((continuous_value hL v).continuousAt.prodMk continuousAt_const))).continuousWithinAt
  have heq : avg (F p n 0 u₁ v - F p n 0 u₂ v) =
      (∫ x in -(p.L / 2)..(p.L / 2), (p.f (value p u₁ x, value p v x, 0) - p.f (value p u₂ x, value p v x, 0))) / p.L := by
    change (F p n 0 u₁ v) 0 - (F p n 0 u₂ v) 0 = _
    simp only [F, proj_apply, ite_eq_left hn0]
    rw [bundle_apply_of_mem hs1.2.1 0, bundle_apply_of_mem hs2.2.1 0]
    change Real.sqrt (q p 0) * (∫ x in -(p.L / 2)..(p.L / 2), p.f (value p u₁ x, value p v x, 0) * mode p 0 x) / p.L -
      Real.sqrt (q p 0) * (∫ x in -(p.L / 2)..(p.L / 2), p.f (value p u₂ x, value p v x, 0) * mode p 0 x) / p.L = _
    simp_rw [q_zero, Real.sqrt_one, one_mul, mode_zero, mul_one]
    rw [← sub_div, ← intervalIntegral.integral_sub
      ((hc_f u₁ hu₁).intervalIntegrable_of_Icc (by linarith))
      ((hc_f u₂ hu₂).intervalIntegrable_of_Icc (by linarith))]
  rw [heq, abs_div, abs_of_pos hL]
  have hpt : ∀ x ∈ domK p,
      |p.f (value p u₁ x, value p v x, 0) - p.f (value p u₂ x, value p v x, 0)| ≤
        (μ p 1 / 8) * |value p u₁ x - value p u₂ x| := fun x hx => by
    let φ : ℝ → ℝ := fun s => p.f (value p u₂ x + s * (value p u₁ x - value p u₂ x), value p v x, 0)
    have hnorm_s : ∀ s ∈ Icc (0 : ℝ) 1, ‖u₂ + s • (u₁ - u₂)‖ < ip.R_inc := fun s hs => by
      rw [show u₂ + s • (u₁ - u₂) = (1 - s) • u₂ + s • u₁ by module]
      refine ((norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1])).trans_lt ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hsp
      · simpa using hu₂
      · exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu₂.le (sub_nonneg.mpr hs.2))
          (mul_lt_mul_of_pos_left hu₁ hsp)).trans_eq (by ring)
    have hφ_d : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt φ (fderiv ℝ p.f (value p (u₂ + s • (u₁ - u₂)) x, value p v x, 0) (1, 0, 0) *
          (value p u₁ x - value p u₂ x)) s := fun s hs => by
      have hvs : value p (u₂ + s • (u₁ - u₂)) x = value p u₂ x + s * (value p u₁ x - value p u₂ x) := by
        rw [value_add hL, value_smul, value_sub' hL]
      have hss := (ip.hsafe_ball 0 ⟨le_rfl, ip.he_safe_pos.le⟩ _ v (hnorm_s s hs) hv).1 x hx
      have hrf : ContDiffAt ℝ ∞ p.f (value p (u₂ + s • (u₁ - u₂)) x, value p v x, 0) :=
        ((contDiffAt_fst.pow 2).sub (contDiffAt_fst.comp (value p (u₂ + s • (u₁ - u₂)) x, value p v x, (0 : ℝ)) contDiffAt_snd)).add hss.1
      have hl : HasDerivAt (fun t : ℝ => (value p u₂ x + t * (value p u₁ x - value p u₂ x), value p v x, (0 : ℝ)))
          (value p u₁ x - value p u₂ x, 0, 0) s :=
        ((((hasDerivAt_id s).mul_const (value p u₁ x - value p u₂ x)).const_add (value p u₂ x)).congr_deriv
          (by rw [one_mul])).prodMk ((hasDerivAt_const s _).prodMk (hasDerivAt_const s _))
      have hf0 : HasFDerivAt p.f (fderiv ℝ p.f (value p (u₂ + s • (u₁ - u₂)) x, value p v x, 0))
          (value p u₂ x + s * (value p u₁ x - value p u₂ x), value p v x, 0) := by
        rw [← hvs]; exact (hrf.differentiableAt (by simp)).hasFDerivAt
      have hcomp := hf0.comp_hasDerivAt (l := p.f) s hl
      exact hcomp.congr_deriv (by
        rw [show (value p u₁ x - value p u₂ x, (0 : ℝ), (0 : ℝ)) =
          (value p u₁ x - value p u₂ x) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by simp, map_smul, smul_eq_mul, mul_comm])
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ)
      (fun s hs => (hφ_d s hs).hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (ip.hd1_small _ (abs_le.mp (hval_in _ (hnorm_s s hs) x)) _ (abs_le.mp (hval_in _ hv x)))
          (abs_nonneg _))
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [φ, Real.norm_eq_abs] using hmvt
  have hI_le : |∫ x in -(p.L / 2)..(p.L / 2), (p.f (value p u₁ x, value p v x, 0) - p.f (value p u₂ x, value p v x, 0))| ≤
      (μ p 1 / 8) * ∫ x in -(p.L / 2)..(p.L / 2), |value p u₁ x - value p u₂ x| := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith)
      (((hc_f u₁ hu₁).sub (hc_f u₂ hu₂)).abs.intervalIntegrable_of_Icc (by linarith))
      ((continuous_const.mul ((continuous_value hL u₁).sub (continuous_value hL u₂)).abs).continuousOn.intervalIntegrable_of_Icc (by linarith))
      hpt
  have hL1_le : (∫ x in -(p.L / 2)..(p.L / 2), |value p u₁ x - value p u₂ x|) / p.L ≤ ‖u₁ - u₂‖ := by
    let w := u₁ - u₂
    rw [intervalIntegral.integral_congr (g := fun x => |value p w x|) fun x _ => by rw [← value_sub' hL]]
    set c := (∫ x in -(p.L / 2)..(p.L / 2), |value p w x|) / p.L
    have hvar : 0 ≤ ∫ x in -(p.L / 2)..(p.L / 2), (|value p w x| - c) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have hexp : ∫ x in -(p.L / 2)..(p.L / 2), (|value p w x| - c) ^ 2 =
        (∫ x in -(p.L / 2)..(p.L / 2), (value p w x) ^ 2) - p.L * c ^ 2 := by
      have hi1 : IntervalIntegrable (fun x => (value p w x) ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
        ((continuous_value hL w).pow 2).intervalIntegrable (μ := volume) _ _
      have hi2 : IntervalIntegrable (fun x => 2 * c * |value p w x|) volume (-(p.L / 2)) (p.L / 2) :=
        ((continuous_value hL w).abs.const_mul (2 * c)).intervalIntegrable (μ := volume) _ _
      have hcon : (fun x => (|value p w x| - c) ^ 2) = fun x => (value p w x) ^ 2 - (2 * c * |value p w x|) + c ^ 2 :=
        funext fun x => by rw [← sq_abs (value p w x)]; ring
      rw [hcon, intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, show p.L / 2 - -(p.L / 2) = p.L by ring,
        show ∫ x in -(p.L / 2)..(p.L / 2), |value p w x| = p.L * c by dsimp only [c]; field_simp [hL.ne']]; ring
    have hcs_sq : c ^ 2 ≤ (∫ x in -(p.L / 2)..(p.L / 2), (value p w x) ^ 2) / p.L := by
      rw [le_div_iff₀ hL]; linarith
    have hpars : (∫ x in -(p.L / 2)..(p.L / 2), (value p w x) ^ 2) / p.L = ∑' j : ℕ, coef p w j * coef p w j := by
      rw [tsum_coef_mul_eq_integral hL w w]; congr 1; exact intervalIntegral.integral_congr fun _ _ => sq _
    have hL2_le : ∑' j : ℕ, coef p w j * coef p w j ≤ ‖w‖ ^ 2 := by
      rw [norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun j => ?_) (by
        refine (summable_sq w).of_nonneg_of_le (fun j => mul_self_nonneg _) fun j => ?_
        unfold coef; rw [← sq, div_pow, Real.sq_sqrt (q_pos p j).le]
        exact div_le_self (sq_nonneg _) (by unfold q; linarith [mu_nonneg p j])) (summable_sq w)
      unfold coef; rw [← sq, div_pow, Real.sq_sqrt (q_pos p j).le]
      exact div_le_self (sq_nonneg _) (by unfold q; linarith [mu_nonneg p j])
    exact le_of_sq_le_sq (hcs_sq.trans (hpars.trans_le hL2_le)) (norm_nonneg w)
  calc _ ≤ ((μ p 1 / 8) * ∫ x in -(p.L / 2)..(p.L / 2), |value p u₁ x - value p u₂ x|) / p.L :=
        div_le_div_of_nonneg_right hI_le hL.le
    _ = (μ p 1 / 8) * ((∫ x in -(p.L / 2)..(p.L / 2), |value p u₁ x - value p u₂ x|) / p.L) := by ring
    _ ≤ (μ p 1 / 8) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_left hL1_le (by have := mu_pos hL one_pos; positivity)

private lemma speed_diff_flat_le {p : Model} (ip : IncomingParams p) (n : ℕ)
    {v : X} {a b' c_q : ℝ} (hon : onLower p n (buildChart ip.rp.fc n) v)
    (hv : ‖v‖ < ip.R_inc) (ha_eq : a = (buildChart ip.rp.fc n).low v) (hb'_eq : b' = avg v)
    (hb'p : 0 < b') (hb_max : b' < ip.rp.b_max) (hQv : ‖Q v‖ ≤ c_q * b')
    (ha_R : |a| < ip.R_inc / 2)
    (hcq_R : c_q ≤ ip.R_inc / (2 * (ip.rp.fc.fb.gp.C_v + 1) * ip.rp.b_max)) :
    |p.f (a, b', 0)| ≤ ip.L_F_e * max ip.rp.fc.fb.gp.C_v 1 * ‖Q v‖ := by
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  let g := buildChart ip.rp.fc n
  have hv_R : ‖v‖ < ip.rp.fc.fb.gp.R_g := by
    linarith [hv, ip.hR_inc_le_V, ip.rp.hV_red_le_Vc, ip.rp.fc.hV_eq, ip.rp.fc.fb.hV₀_pos, ip.rp.fc.fb.hV₀_le, ip.rp.fc.fb.gp.hV_le_R]
  have hdiff_u : ‖g.U a v - flat a‖ ≤ ip.rp.fc.fb.gp.C_v * ‖Q v‖ := by
    rw [show g.U a v - flat a = graphFluct p hL ip.rp.fc.fb.gp n a v by change flat a + _ - flat a = _; abel]
    exact norm_graphFluct_le_Q hL ip.rp.fc.fb.gp n a hv_R
  have hflat_a : ‖flat a‖ < ip.R_inc := by rw [Spectral.norm_flat]; linarith [ip.hR_inc_pos]
  have hu_lt : ‖g.U a v‖ < ip.R_inc := by
    have hD : 0 < 2 * (ip.rp.fc.fb.gp.C_v + 1) * ip.rp.b_max := by
      have := ip.rp.fc.fb.gp.hC_v_pos; have := ip.rp.hb_max_pos; positivity
    have h1 : ‖Q v‖ < ip.R_inc / (2 * (ip.rp.fc.fb.gp.C_v + 1)) := by
      have hmul : c_q * b' < ip.R_inc / (2 * (ip.rp.fc.fb.gp.C_v + 1) * ip.rp.b_max) * ip.rp.b_max :=
        (mul_le_mul_of_nonneg_right hcq_R hb'p.le).trans_lt
          (mul_lt_mul_of_pos_left hb_max (div_pos ip.hR_inc_pos hD))
      have heq : ip.R_inc / (2 * (ip.rp.fc.fb.gp.C_v + 1) * ip.rp.b_max) * ip.rp.b_max =
          ip.R_inc / (2 * (ip.rp.fc.fb.gp.C_v + 1)) := by field_simp [ip.rp.hb_max_pos.ne']
      exact (hQv.trans_lt hmul).trans_eq heq
    have hfl_lt : ip.rp.fc.fb.gp.C_v * ‖Q v‖ < ip.R_inc / 2 :=
      (mul_lt_mul_of_pos_left h1 ip.rp.fc.fb.gp.hC_v_pos).trans_le (by
        rw [mul_div_assoc', div_le_div_iff₀ (by linarith [ip.rp.fc.fb.gp.hC_v_pos]) (by norm_num)]
        linarith [ip.hR_inc_pos])
    have htri : ‖g.U a v‖ ≤ ‖flat a‖ + ‖g.U a v - flat a‖ := by
      simpa [add_sub_cancel] using norm_add_le (flat a) (g.U a v - flat a)
    linarith [htri, hdiff_u, hfl_lt, Spectral.norm_flat a]
  have hfb_lt : ‖flat b'‖ < ip.R_inc := by
    rw [Spectral.norm_flat, hb'_eq]; exact (lp.norm_apply_le_norm (by simp) v 0).trans_lt hv
  have hs_fl := ip.hsafe_ball 0 ⟨le_rfl, ip.he_safe_pos.le⟩ _ _ hflat_a hfb_lt
  have hfl_eq : speed p n g a v - p.f (a, b', 0) =
      avg (F p n 0 (g.U a v) v - F p n 0 (flat a) (flat b')) := by
    change avg (F p n 0 (g.U a v) v) - p.f (a, b', 0) = _
    rw [← avg_F_flat_eq hL n a b' hs_fl]; rfl
  have hmx : max ‖g.U a v - flat a‖ ‖v - flat b'‖ ≤ max ip.rp.fc.fb.gp.C_v 1 * ‖Q v‖ :=
    max_le (hdiff_u.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (by rw [hb'_eq]; change ‖Q v‖ ≤ _; exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
  calc |p.f (a, b', 0)| = |avg (F p n 0 (g.U a v) v - F p n 0 (flat a) (flat b'))| := by
        rw [← hfl_eq, ha_eq, hon.2.2.1, zero_sub, abs_neg]
    _ ≤ ‖F p n 0 (g.U a v) v - F p n 0 (flat a) (flat b')‖ := lp.norm_apply_le_norm (by simp) _ 0
    _ ≤ ip.L_F_e * max ‖g.U a v - flat a‖ ‖v - flat b'‖ :=
        ip.hF_lip n 0 ⟨le_rfl, ip.he_safe_pos.le⟩ _ _ _ _ hu_lt hv hflat_a hfb_lt
    _ ≤ ip.L_F_e * max ip.rp.fc.fb.gp.C_v 1 * ‖Q v‖ :=
        (mul_le_mul_of_nonneg_left hmx (by linarith [ip.hL_F_e_ge])).trans_eq (by ring)

/-- `g.low v = -√(avg v) + O(avg v + ‖Q v‖ / √(avg v))` from `admissible p`. -/
lemma low_approx_neg_sqrt {p : Model} (ip : IncomingParams p) (ha : admissible p) :
    ∃ b_lo > (0 : ℝ), b_lo ≤ ip.rp.b_max ∧ ∃ c_q > (0 : ℝ), ∃ C_1 > (0 : ℝ), ∃ C_2 > (0 : ℝ),
      ∀ (n : ℕ) {v : X},
        onLower p n (buildChart ip.rp.fc n) v → ‖v‖ < ip.R_inc →
        avg v ∈ Ioo 0 b_lo → ‖Q v‖ ≤ c_q * avg v →
        |((buildChart ip.rp.fc n).low v) + Real.sqrt (avg v)| ≤
          C_1 * avg v + C_2 * ‖Q v‖ / Real.sqrt (avg v) := by
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  obtain ⟨_, _, C_H, hC_H, hev⟩ := ha
  obtain ⟨r_H, hr_H, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set L_Q : ℝ := ip.L_F_e * max ip.rp.fc.fb.gp.C_v 1
  have hL_Q : 0 < L_Q := mul_pos (lt_of_lt_of_le one_pos ip.hL_F_e_ge) (lt_of_lt_of_le one_pos (le_max_right _ _))
  set C_f := (8 / 3 : ℝ) * ip.rp.fc.fb.C_a0 * (2 * ip.rp.fc.fb.C_z + 1)
  have hC_f : 0 < C_f := by have := ip.rp.fc.fb.hC_a0_pos; have := ip.rp.fc.fb.hC_z_pos; positivity
  set K_a := Real.sqrt ((12 / 5 : ℝ) * (1 + 2 * ip.rp.fc.fb.C_z)) + C_f
  have hK_a : 0 < K_a := by positivity
  set b_lo := min (min ip.rp.b_max (min (r_H / 8) 1))
    (min ((min (r_H / 8) (ip.R_inc / 2) / (K_a + 1)) ^ 2) (1 / (8 * C_H * (K_a ^ 3 + K_a + 1) + 1) ^ 2))
  set c_q := min (1 / (8 * L_Q)) (min (1 / (4 * C_f + 1)) (min 1 (ip.R_inc / (2 * (ip.rp.fc.fb.gp.C_v + 1) * ip.rp.b_max))))
  set C_1 := C_H * (K_a ^ 3 + K_a + 1) + 1
  set C_2 := L_Q + 1
  have hb_lo : 0 < b_lo := by have := ip.rp.hb_max_pos; have := ip.hR_inc_pos; positivity
  have hc_q : 0 < c_q := by have := ip.rp.hb_max_pos; have := ip.hR_inc_pos; have := ip.rp.fc.fb.gp.hC_v_pos; positivity
  refine ⟨b_lo, hb_lo, (min_le_left _ _).trans (min_le_left _ _), c_q, hc_q,
    C_1, by positivity, C_2, by positivity, fun n {v} hon hv hbv hQv => ?_⟩
  let g := buildChart ip.rp.fc n
  let a := g.low v
  let b' := avg v
  have hb'p : 0 < b' := hbv.1
  have hb'_lt : b' < b_lo := hbv.2
  have hb'_1 : b' ≤ 1 := hb'_lt.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsqrt_p : 0 < Real.sqrt b' := Real.sqrt_pos.mpr hb'p
  have hQv_b : ‖Q v‖ ≤ b' := hQv.trans (by
    have h1 : c_q ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith)
  have hok := chartOK_buildChart ip.rp.fc n (B := ⟨0, 0, 0, 0⟩) (by simpa using ip.rp.fc.hA_pos) ip.rp.fc.hV_pos
  have hQvZ : ‖Q v‖ < ip.rp.fc.Z_c := hon.1.2.2
  have hfold_bd : |g.fold (Q v)| ≤ C_f * ‖Q v‖ := chart_fold_norm_le ip.rp.fc n hQvZ
  have hmin_bd : |g.hgt (g.fold (Q v)) (Q v)| ≤ 2 * ip.rp.fc.fb.C_z * ‖Q v‖ := by
    have h := hgt_min_lipschitz ip.rp.fc n (z₂ := 0) hQvZ (by rw [norm_zero]; exact ip.rp.fc.hZ_pos)
    rwa [hok.2.2.2.1, hok.2.2.2.2.1, sub_zero, sub_zero] at h
  have hht_eq : g.hgt a (Q v) = b' := ((hok.2.2.2.2.2.2 v hon.1 a hon.2.1).2.1).mp hon.2.2.1 |>.symm
  have hht_le : g.height v ≤ (1 + 2 * ip.rp.fc.fb.C_z) * b' := by
    change b' - g.hgt (g.fold (Q v)) (Q v) ≤ _
    have h2 := mul_le_mul_of_nonneg_left hQv_b (by linarith [ip.rp.fc.fb.hC_z_pos] : 0 ≤ 2 * ip.rp.fc.fb.C_z)
    linarith [(abs_le.mp hmin_bd).1]
  have hquad : (5 / 12 : ℝ) * (a - g.fold (Q v)) ^ 2 ≤ g.height v := by
    have h1 := (chart_hgt_quad ip.rp.fc n hon.2.1.le hQvZ).1
    exact h1.trans_eq (by change g.hgt a (Q v) - _ = b' - _; rw [hht_eq])
  have ha_Ka : |a| ≤ K_a * Real.sqrt b' := by
    have hd : |a - g.fold (Q v)| ≤ Real.sqrt ((12 / 5 : ℝ) * (1 + 2 * ip.rp.fc.fb.C_z)) * Real.sqrt b' := by
      rw [← Real.sqrt_mul (by have := ip.rp.fc.fb.hC_z_pos; positivity), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsr : b' ≤ Real.sqrt b' := (Real.le_sqrt hb'p.le hb'p.le).mpr (by nlinarith)
    have hf : |g.fold (Q v)| ≤ C_f * Real.sqrt b' := hfold_bd.trans (mul_le_mul_of_nonneg_left (hQv_b.trans hsr) hC_f.le)
    have htri : |a| ≤ |a - g.fold (Q v)| + |g.fold (Q v)| := by
      simpa [sub_add_cancel] using abs_add_le (a - g.fold (Q v)) (g.fold (Q v))
    linarith
  have ha_min : |a| < min (r_H / 8) (ip.R_inc / 2) := by
    have h1 : b' < (min (r_H / 8) (ip.R_inc / 2) / (K_a + 1)) ^ 2 :=
      hb'_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : Real.sqrt b' < min (r_H / 8) (ip.R_inc / 2) / (K_a + 1) :=
      (Real.sqrt_lt_sqrt hb'p.le h1).trans_eq (Real.sqrt_sq (by have := ip.hR_inc_pos; positivity))
    calc |a| ≤ K_a * Real.sqrt b' := ha_Ka
      _ < K_a * (min (r_H / 8) (ip.R_inc / 2) / (K_a + 1)) := mul_lt_mul_of_pos_left h2 hK_a
      _ ≤ min (r_H / 8) (ip.R_inc / 2) := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [lt_min (by positivity : 0 < r_H / 8) (by linarith [ip.hR_inc_pos] : 0 < ip.R_inc / 2)]
  have hb'_rH : b' < r_H / 8 := hb'_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdist : dist (a, b', (0 : ℝ)) 0 < r_H := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, abs_zero, abs_of_pos hb'p]
    exact max_lt (by linarith [ha_min.trans_le (min_le_left _ _)]) (max_lt (by linarith) hr_H)
  have hsp_diff : |p.f (a, b', 0)| ≤ L_Q * ‖Q v‖ :=
    speed_diff_flat_le ip n hon hv rfl rfl hb'p
      (hb'_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hQv
      (ha_min.trans_le (min_le_right _ _))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hH_bd : |a ^ 2 - b'| ≤ C_H * (K_a ^ 3 + K_a + 1) * (b' * Real.sqrt b') + L_Q * ‖Q v‖ := by
    have hH := (hball hdist).2 le_rfl; simp only [zero_add] at hH
    have heq : a ^ 2 - b' = p.f (a, b', 0) - p.H (a, b', 0) := by simp [Model.f]
    have ht1 : |a * b'| ≤ K_a * (b' * Real.sqrt b') := by
      rw [abs_mul, abs_of_pos hb'p]
      exact (mul_le_mul_of_nonneg_right ha_Ka hb'p.le).trans_eq (by ring)
    have ht2 : b' ^ 2 ≤ b' * Real.sqrt b' := by
      have hsr : b' ≤ Real.sqrt b' := (Real.le_sqrt hb'p.le hb'p.le).mpr (by nlinarith)
      rw [sq]; exact mul_le_mul_of_nonneg_left hsr hb'p.le
    have ht3 : |a| ^ 3 ≤ K_a ^ 3 * (b' * Real.sqrt b') :=
      (pow_le_pow_left₀ (abs_nonneg a) ha_Ka 3).trans_eq (by
        calc (K_a * Real.sqrt b') ^ 3 = K_a ^ 3 * ((Real.sqrt b') ^ 2 * Real.sqrt b') := by ring
          _ = K_a ^ 3 * (b' * Real.sqrt b') := by rw [Real.sq_sqrt hb'p.le])
    have hsum : |a * b'| + b' ^ 2 + |a| ^ 3 ≤ (K_a ^ 3 + K_a + 1) * (b' * Real.sqrt b') := by linarith
    have hCH_le := mul_le_mul_of_nonneg_left hsum hC_H.le
    rw [heq]; exact (abs_sub _ _).trans (by linarith [hsp_diff, hH, hCH_le])
  have ha_neg : a < 0 := by
    by_contra hnn; push Not at hnn
    have hf1 : C_f * ‖Q v‖ ≤ C_f * (1 / (4 * C_f + 1)) * b' :=
      (mul_le_mul_of_nonneg_left (hQv.trans (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) hb'p.le)) hC_f.le).trans_eq (by ring)
    have hf2 : C_f * (1 / (4 * C_f + 1)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1 : a ≤ b' / 4 := by
      have ha_le : a ≤ C_f * ‖Q v‖ := hon.2.2.2.1.trans ((le_abs_self _).trans hfold_bd)
      have hf3 : C_f * (1 / (4 * C_f + 1)) * b' ≤ (1 / 4) * b' := mul_le_mul_of_nonneg_right hf2 hb'p.le
      linarith
    have hLQ_sm : L_Q * ‖Q v‖ ≤ b' / 8 :=
      (mul_le_mul_of_nonneg_left (hQv.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hb'p.le)) hL_Q.le).trans_eq
        (by dsimp only [b']; field_simp [hL_Q.ne'])
    have hCH_sm : C_H * (K_a ^ 3 + K_a + 1) * (b' * Real.sqrt b') ≤ b' / 8 := by
      have hD_pos : (0 : ℝ) < 8 * C_H * (K_a ^ 3 + K_a + 1) + 1 := by positivity
      have hsr : Real.sqrt b' ≤ 1 / (8 * C_H * (K_a ^ 3 + K_a + 1) + 1) := by
        have hle := hb'_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
        rw [show (1 : ℝ) / (8 * C_H * (K_a ^ 3 + K_a + 1) + 1) ^ 2 = (1 / (8 * C_H * (K_a ^ 3 + K_a + 1) + 1)) ^ 2 by
          rw [div_pow, one_pow]] at hle
        exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
      have hprod : C_H * (K_a ^ 3 + K_a + 1) * Real.sqrt b' ≤ 1 / 8 := by
        have hm := (le_div_iff₀ hD_pos).mp hsr
        linarith only [hm, Real.sqrt_nonneg b']
      calc C_H * (K_a ^ 3 + K_a + 1) * (b' * Real.sqrt b')
          = (C_H * (K_a ^ 3 + K_a + 1) * Real.sqrt b') * b' := by ring
        _ ≤ (1 / 8) * b' := mul_le_mul_of_nonneg_right hprod hb'p.le
        _ = b' / 8 := by ring
    have ha_sq : a ^ 2 ≤ b' / 16 := by
      have hsq1 : a ^ 2 ≤ (b' / 4) ^ 2 := pow_le_pow_left₀ hnn h1 2
      have hb_sq : b' ^ 2 ≤ b' := by rw [sq]; exact mul_le_of_le_one_right hb'p.le hb'_1
      linarith only [hsq1, hb_sq]
    linarith only [(abs_le.mp hH_bd).1, ha_sq, hLQ_sm, hCH_sm, hb'p]
  have hfact : |a + Real.sqrt b'| * (Real.sqrt b' - a) = |a ^ 2 - b'| := by
    have hsq_eq : a ^ 2 - b' = (a + Real.sqrt b') * (a - Real.sqrt b') := by
      have hs := Real.sq_sqrt hb'p.le
      calc a ^ 2 - b' = a ^ 2 - (Real.sqrt b') ^ 2 := by rw [hs]
        _ = (a + Real.sqrt b') * (a - Real.sqrt b') := by ring
    rw [hsq_eq, abs_mul, show |a - Real.sqrt b'| = Real.sqrt b' - a by
      rw [abs_of_neg (by linarith only [ha_neg, hsqrt_p])]; ring]
  calc |a + Real.sqrt b'| ≤ |a ^ 2 - b'| / Real.sqrt b' := by
        rw [le_div_iff₀ hsqrt_p]
        exact (mul_le_mul_of_nonneg_left (by linarith only [ha_neg] : Real.sqrt b' ≤ Real.sqrt b' - a) (abs_nonneg _)).trans_eq hfact
    _ ≤ (C_H * (K_a ^ 3 + K_a + 1) * (b' * Real.sqrt b') + L_Q * ‖Q v‖) / Real.sqrt b' :=
        div_le_div_of_nonneg_right hH_bd hsqrt_p.le
    _ = C_H * (K_a ^ 3 + K_a + 1) * b' + L_Q * ‖Q v‖ / Real.sqrt b' := by field_simp [hsqrt_p.ne']
    _ ≤ C_1 * b' + C_2 * ‖Q v‖ / Real.sqrt b' := by
        have h1 : C_H * (K_a ^ 3 + K_a + 1) * b' ≤ C_1 * b' :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_1]; linarith only []) hb'p.le
        have h2 : L_Q * ‖Q v‖ / Real.sqrt b' ≤ C_2 * ‖Q v‖ / Real.sqrt b' :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [C_2]; linarith only []) (norm_nonneg _)) hsqrt_p.le
        linarith only [h1, h2]

end FoldExit.Incoming
