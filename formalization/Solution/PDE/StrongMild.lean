module

public import Statement
public import Solution.Spectral.Scale
public import Solution.PDE.Mild
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # Analytic Semigroup Smoothing & Endpoint Regularity (§3.4)

Provides rank-uniform smoothing estimates for `heat p (d * t)` and `mild` solutions:
- `lapHeat p d t : X →L[ℝ] X`: `Δ e^{d t Δ}` (totalized to `0` for `d * t ≤ 0`)
- `norm_lapHeat_le`: `‖lapHeat p d t‖ ≤ (d * t)⁻¹` for `0 < d * t`
- `lap_heat_apply`, `hasDerivAt_heat_coord`
- `mild_holder_half`: uniform `1/2`-Hölder estimate on `Icc s₁ T` for `s < s₁ ≤ T`
- `mild_lap_and_deriv_of_holder`: endpoint Laplacian membership `lap p (y T) (d⁻¹ • (V - b T))`
  and left derivative `HasDerivWithinAt y V (Iic T) T` when `b` is `α`-Hölder at `T` (`0 < α ≤ 1`).
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical

namespace FoldExit.PDE

open FoldExit.Spectral

/-! ### 1. Elementary exponential bounds -/

lemma mul_exp_neg_le_one {x : ℝ} (_hx : 0 ≤ x) : x * Real.exp (-x) ≤ 1 := by
  have h1 : x ≤ Real.exp x := le_trans (by linarith) (Real.add_one_le_exp x)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
  exact h1

private lemma sqrt_mul_exp_neg_le_one {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x * Real.exp (-x) ≤ 1 := by
  have h1 : Real.sqrt x ≤ Real.exp x := by
    have hsq : Real.sqrt x ≤ 1 + x := by
      by_cases h : x ≤ 1
      · exact (Real.sqrt_le_one.mpr h).trans (by linarith)
      · push Not at h
        have : Real.sqrt x ≤ x := by
          calc Real.sqrt x ≤ Real.sqrt (x * x) := Real.sqrt_le_sqrt (by nlinarith)
            _ = x := Real.sqrt_mul_self hx
        linarith
    exact hsq.trans (by linarith [Real.add_one_le_exp x])
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
  exact h1

private lemma one_sub_exp_neg_le_sqrt {x : ℝ} (hx : 0 ≤ x) : 1 - Real.exp (-x) ≤ Real.sqrt x := by
  by_cases h : x ≤ 1
  · have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    have h2 : x ≤ Real.sqrt x := by
      calc x = Real.sqrt (x * x) := (Real.sqrt_mul_self hx).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (by nlinarith)
    exact h1.trans h2
  · push Not at h
    have h1 : 1 - Real.exp (-x) ≤ 1 := by linarith [Real.exp_pos (-x)]
    have h2 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h.le
    exact h1.trans h2

/-! ### 2. `lapHeat` operator -/

def lapHeat (p : Model) (d t : ℝ) : X →L[ℝ] X :=
  if h : 0 < d * t then
    diagCLM (fun j => -μ p j * Real.exp (-d * μ p j * t)) (d * t)⁻¹
      (inv_nonneg.mpr h.le)
      fun j => by
        have hμ : 0 ≤ μ p j := mu_nonneg p j
        have hx : 0 ≤ d * μ p j * t := by nlinarith
        rw [abs_mul, abs_neg, abs_of_nonneg hμ, abs_of_pos (Real.exp_pos _),
          show -d * μ p j * t = -(d * μ p j * t) by ring]
        calc μ p j * Real.exp (-(d * μ p j * t))
            = (d * t)⁻¹ * ((d * μ p j * t) * Real.exp (-(d * μ p j * t))) := by
              have hd_ne : d ≠ 0 := left_ne_zero_of_mul h.ne'
              have ht_ne : t ≠ 0 := right_ne_zero_of_mul h.ne'
              field_simp [hd_ne, ht_ne]
          _ ≤ (d * t)⁻¹ * 1 := mul_le_mul_of_nonneg_left (mul_exp_neg_le_one hx) (inv_nonneg.mpr h.le)
          _ = (d * t)⁻¹ := mul_one _
  else 0

theorem lapHeat_apply {p : Model} {d t : ℝ} (hdt : 0 < d * t) (u : X) (j : ℕ) :
    lapHeat p d t u j = -μ p j * Real.exp (-d * μ p j * t) * u j := by
  simp only [lapHeat, hdt, ↓reduceDIte, diagCLM_apply]

theorem norm_lapHeat_le {p : Model} {d t : ℝ} (hdt : 0 < d * t) :
    ‖lapHeat p d t‖ ≤ (d * t)⁻¹ := by
  simp only [lapHeat, hdt, ↓reduceDIte]
  exact norm_diagCLM_le _ _ _ _

theorem norm_lapHeat_apply_le {p : Model} {d t : ℝ} (hdt : 0 < d * t) (u : X) :
    ‖lapHeat p d t u‖ ≤ (d * t)⁻¹ * ‖u‖ :=
  ((lapHeat p d t).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (norm_lapHeat_le hdt) (norm_nonneg u))

theorem lapHeat_zero_coord {p : Model} (d t : ℝ) (u : X) : lapHeat p d t u 0 = 0 := by
  by_cases hdt : 0 < d * t
  · simp [lapHeat_apply hdt, mu_zero]
  · simp [lapHeat, hdt]

theorem lap_heat_apply {p : Model} {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (u : X) :
    lap p (heat p (d * t) u) (lapHeat p d t u) := by
  have hdt : 0 < d * t := mul_pos hd ht
  intro j
  rw [heat_apply p (d * t) hdt.le, lapHeat_apply hdt,
    show -μ p j * (d * t) = -d * μ p j * t by ring]; ring

private lemma lapHeat_coord_sq_le {p : Model} {d t c : ℝ} (hdt : 0 < d * t) (hc : 0 < c)
    (hle : c ≤ d * t) (u : X) (j : ℕ) :
    (lapHeat p d t u j) ^ 2 ≤ c⁻¹ ^ 2 * (u j) ^ 2 := by
  have hμ : 0 ≤ μ p j := mu_nonneg p j
  rw [lapHeat_apply hdt, mul_pow]
  have h1 : μ p j * Real.exp (-(d * μ p j * t)) ≤ c⁻¹ := by
    have hpos : 0 ≤ d * μ p j * t := by nlinarith
    have hd_ne : d ≠ 0 := left_ne_zero_of_mul hdt.ne'
    have ht_ne : t ≠ 0 := right_ne_zero_of_mul hdt.ne'
    calc μ p j * Real.exp (-(d * μ p j * t))
        = (d * t)⁻¹ * ((d * μ p j * t) * Real.exp (-(d * μ p j * t))) := by
          field_simp [hd_ne, ht_ne]
      _ ≤ (d * t)⁻¹ * 1 := mul_le_mul_of_nonneg_left (mul_exp_neg_le_one hpos) (inv_nonneg.mpr hdt.le)
      _ ≤ c⁻¹ := by rw [mul_one]; exact inv_anti₀ hc hle
  have h2 : (-μ p j * Real.exp (-d * μ p j * t)) ^ 2 ≤ c⁻¹ ^ 2 := by
    rw [show -d * μ p j * t = -(d * μ p j * t) by ring, neg_mul, neg_sq]
    have hnn : 0 ≤ μ p j * Real.exp (-(d * μ p j * t)) := mul_nonneg hμ (Real.exp_pos _).le
    nlinarith [inv_nonneg.mpr hc.le]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

theorem continuousOn_lapHeat_apply_pair {p : Model} {d : ℝ} (hd : 0 < d) {I : Set ℝ}
    {τ : ℝ → ℝ} {f : ℝ → X}
    (hτ_c : ContinuousOn τ I) (hτ_pos : ∀ r ∈ I, 0 < τ r) (hf_c : ContinuousOn f I) :
    ContinuousOn (fun r => lapHeat p d (τ r) (f r)) I := by
  intro r₀ hr₀
  have hτ₀ : 0 < τ r₀ := hτ_pos r₀ hr₀
  have hdt₀ : 0 < d * τ r₀ := mul_pos hd hτ₀
  have hτ_ev : ∀ᶠ r in 𝓝[I] r₀, d * τ r₀ / 2 < d * τ r :=
    (continuousWithinAt_const.mul (hτ_c r₀ hr₀)).eventually (lt_mem_nhds (half_lt_self hdt₀))
  have hterm : ∀ j : ℕ, ContinuousWithinAt (fun r => lapHeat p d (τ r) (f r) j) I r₀ := fun j => by
    have h1 : ContinuousWithinAt (fun r => -μ p j * Real.exp (-d * μ p j * τ r)) I r₀ :=
      continuousWithinAt_const.mul (Real.continuous_exp.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.mul (hτ_c r₀ hr₀)))
    have h2 : ContinuousWithinAt (fun r => f r j) I r₀ :=
      (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j).continuous.continuousAt.comp_continuousWithinAt (hf_c r₀ hr₀)
    exact (h1.mul h2).congr_of_eventuallyEq
      (by filter_upwards [hτ_ev] with r hr; rw [lapHeat_apply (by linarith)]; rfl)
      (lapHeat_apply hdt₀ _ _)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hsum_f := summable_sq (f r₀)
  have htend_f : Tendsto (fun n => ∑ i ∈ Finset.range n, (f r₀ i) ^ 2) atTop (𝓝 (∑' i, (f r₀ i) ^ 2)) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun j => sq_nonneg (f r₀ j)) (∑' i, (f r₀ i) ^ 2)).mp hsum_f.hasSum
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_f (((d * τ r₀ / 2) * (ε / 8)) ^ 2) (by positivity)
  have htail_f : ∑' j : ℕ, (f r₀ (j + N)) ^ 2 < ((d * τ r₀ / 2) * (ε / 8)) ^ 2 := by
    have h1 := hN N le_rfl; rw [Real.dist_eq, ← hsum_f.sum_add_tsum_nat_add N] at h1
    have hnn : 0 ≤ ∑' j : ℕ, (f r₀ (j + N)) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    rw [show ∑ i ∈ Finset.range N, (f r₀ i) ^ 2 -
      (∑ i ∈ Finset.range N, (f r₀ i) ^ 2 + ∑' i, (f r₀ (i + N)) ^ 2) =
      -(∑' i, (f r₀ (i + N)) ^ 2) by ring, abs_neg, abs_of_nonneg hnn] at h1
    exact h1
  have hfin_c : ∀ M : ℕ, ContinuousWithinAt
      (fun r => ∑ j ∈ Finset.range M, (lapHeat p d (τ r) (f r) j - lapHeat p d (τ r₀) (f r₀) j) ^ 2) I r₀ := by
    intro M; induction M with
    | zero => simpa using continuousWithinAt_const
    | succ M ih =>
      have hM : ContinuousWithinAt (fun r => (lapHeat p d (τ r) (f r) M - lapHeat p d (τ r₀) (f r₀) M) ^ 2) I r₀ :=
        ((hterm M).sub continuousWithinAt_const).pow 2
      have hadd := ih.add hM
      refine hadd.congr (fun r _ => ?_) ?_
      · exact Finset.sum_range_succ (fun j => (lapHeat p d (τ r) (f r) j - lapHeat p d (τ r₀) (f r₀) j) ^ 2) M
      · exact Finset.sum_range_succ (fun j => (lapHeat p d (τ r₀) (f r₀) j - lapHeat p d (τ r₀) (f r₀) j) ^ 2) M
  have hfin : ∀ᶠ r in 𝓝[I] r₀, ∑ j ∈ Finset.range N, (lapHeat p d (τ r) (f r) j - lapHeat p d (τ r₀) (f r₀) j) ^ 2 < (ε / 4) ^ 2 := by
    have h0 : ∑ j ∈ Finset.range N, (lapHeat p d (τ r₀) (f r₀) j - lapHeat p d (τ r₀) (f r₀) j) ^ 2 = 0 := by simp
    exact (hfin_c N).eventually (by change ∀ᶠ y in 𝓝 (∑ j ∈ Finset.range N, _), y < (ε / 4) ^ 2; rw [h0]; exact gt_mem_nhds (by positivity))
  have hf_ev : ∀ᶠ r in 𝓝[I] r₀, ‖f r - f r₀‖ < (d * τ r₀ / 2) * (ε / 8) :=
    Filter.Eventually.mono (Metric.tendsto_nhds.mp (hf_c r₀ hr₀) ((d * τ r₀ / 2) * (ε / 8)) (by positivity))
      fun r hr => by rwa [dist_eq_norm] at hr
  have hev : {r | (d * τ r₀ / 2 < d * τ r ∧
        ∑ j ∈ Finset.range N, (lapHeat p d (τ r) (f r) j - lapHeat p d (τ r₀) (f r₀) j) ^ 2 < (ε / 4) ^ 2) ∧
      ‖f r - f r₀‖ < (d * τ r₀ / 2) * (ε / 8)} ∈ 𝓝[I] r₀ :=
    (hτ_ev.and hfin).and hf_ev
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ, hδ, fun r hr hdist => ?_⟩
  obtain ⟨⟨hrτ, hrfin⟩, hrf⟩ := hδ_sub ⟨hdist, hr⟩
  have hdt_r : 0 < d * τ r := by linarith
  have hinv_r : (d * τ r)⁻¹ ≤ (d * τ r₀ / 2)⁻¹ := inv_anti₀ (half_pos hdt₀) hrτ.le
  have hinv_0 : (d * τ r₀)⁻¹ ≤ (d * τ r₀ / 2)⁻¹ := inv_anti₀ (half_pos hdt₀) (by linarith)
  rw [dist_eq_norm]
  have hsq_bd : ‖lapHeat p d (τ r) (f r) - lapHeat p d (τ r₀) (f r₀)‖ ^ 2 < ε ^ 2 := by
    have hnorm_sq : ‖lapHeat p d (τ r) (f r) - lapHeat p d (τ r₀) (f r₀)‖ ^ 2 =
        ∑' j : ℕ, ((lapHeat p d (τ r) (f r) - lapHeat p d (τ r₀) (f r₀)) j) ^ 2 := by
      have := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ENNReal).toReal)
        (lapHeat p d (τ r) (f r) - lapHeat p d (τ r₀) (f r₀))
      simpa [Real.norm_eq_abs, sq_abs] using this
    rw [hnorm_sq, ← (summable_sq (lapHeat p d (τ r) (f r) - lapHeat p d (τ r₀) (f r₀))).sum_add_tsum_nat_add N]
    have hcoord_eq : ∀ j : ℕ, (lapHeat p d (τ r) (f r) - lapHeat p d (τ r₀) (f r₀)) j =
        lapHeat p d (τ r) (f r) j - lapHeat p d (τ r₀) (f r₀) j := fun _ => rfl
    simp_rw [hcoord_eq]
    have htail_r : ∑' j : ℕ, (lapHeat p d (τ r) (f r) (j + N) - lapHeat p d (τ r₀) (f r₀) (j + N)) ^ 2 ≤
        2 * (d * τ r₀ / 2)⁻¹ ^ 2 * (∑' j : ℕ, (f r (j + N)) ^ 2 + ∑' j : ℕ, (f r₀ (j + N)) ^ 2) := by
      have hs_r := (summable_sq (f r)).comp_injective (add_left_injective N)
      have hs_0 := (summable_sq (f r₀)).comp_injective (add_left_injective N)
      have hs_l := (summable_sq (lapHeat p d (τ r) (f r) - lapHeat p d (τ r₀) (f r₀))).comp_injective (add_left_injective N)
      have hterm_le : ∀ j : ℕ,
          (lapHeat p d (τ r) (f r) (j + N) - lapHeat p d (τ r₀) (f r₀) (j + N)) ^ 2 ≤
          2 * (d * τ r₀ / 2)⁻¹ ^ 2 * ((f r (j + N)) ^ 2 + (f r₀ (j + N)) ^ 2) := fun j => by
        have h1 := lapHeat_coord_sq_le (p := p) hdt_r (half_pos hdt₀) hrτ.le (f r) (j + N)
        have h2 := lapHeat_coord_sq_le (p := p) hdt₀ (half_pos hdt₀) (by linarith) (f r₀) (j + N)
        nlinarith [sq_nonneg (lapHeat p d (τ r) (f r) (j + N) + lapHeat p d (τ r₀) (f r₀) (j + N))]
      have hsum_le := hs_l.tsum_le_tsum hterm_le ((hs_r.add hs_0).mul_left (2 * (d * τ r₀ / 2)⁻¹ ^ 2))
      rw [tsum_mul_left] at hsum_le
      refine hsum_le.trans_eq ?_
      exact congrArg (2 * (d * τ r₀ / 2)⁻¹ ^ 2 * ·) (hs_r.tsum_add hs_0)
    have hf_tail_r : ∑' j : ℕ, (f r (j + N)) ^ 2 ≤ 2 * (‖f r - f r₀‖ ^ 2 + ∑' j : ℕ, (f r₀ (j + N)) ^ 2) := by
      have hs_d := (summable_sq (f r - f r₀)).comp_injective (add_left_injective N)
      have hs_0 := (summable_sq (f r₀)).comp_injective (add_left_injective N)
      have hs_r := (summable_sq (f r)).comp_injective (add_left_injective N)
      calc _ ≤ ∑' j : ℕ, 2 * (((f r - f r₀) (j + N)) ^ 2 + (f r₀ (j + N)) ^ 2) :=
            hs_r.tsum_le_tsum (fun j => by
              dsimp only [Function.comp_apply]
              have : (f r - f r₀) (j + N) = f r (j + N) - f r₀ (j + N) := rfl
              rw [this]; nlinarith [sq_nonneg (f r (j + N) - 2 * f r₀ (j + N))])
              ((hs_d.add hs_0).mul_left 2)
        _ = 2 * (∑' j : ℕ, ((f r - f r₀) (j + N)) ^ 2 + ∑' j : ℕ, (f r₀ (j + N)) ^ 2) := by
            rw [tsum_mul_left]; exact congrArg (2 * ·) (hs_d.tsum_add hs_0)
        _ ≤ 2 * (‖f r - f r₀‖ ^ 2 + ∑' j : ℕ, (f r₀ (j + N)) ^ 2) := by
            gcongr
            have htot : ‖f r - f r₀‖ ^ 2 = ∑' j : ℕ, ((f r - f r₀) j) ^ 2 := by
              have := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ENNReal).toReal) (f r - f r₀)
              simpa [Real.norm_eq_abs, sq_abs] using this
            rw [htot, ← (summable_sq (f r - f r₀)).sum_add_tsum_nat_add N]
            linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range N) => sq_nonneg ((f r - f r₀) i)]
    have hfd_sq : ‖f r - f r₀‖ ^ 2 < ((d * τ r₀ / 2) * (ε / 8)) ^ 2 := by nlinarith [norm_nonneg (f r - f r₀)]
    have hcancel : (d * τ r₀ / 2)⁻¹ ^ 2 * ((d * τ r₀ / 2) * (ε / 8)) ^ 2 = (ε / 8) ^ 2 := by
      field_simp [(half_pos hdt₀).ne']
    nlinarith [htail_r, hf_tail_r, hfd_sq, htail_f, hcancel, hrfin]
  have hlt : ‖lapHeat p d (τ r) (f r) - lapHeat p d (τ r₀) (f r₀)‖ < ε := by
    nlinarith [norm_nonneg (lapHeat p d (τ r) (f r) - lapHeat p d (τ r₀) (f r₀))]
  exact hlt

/-! ### 3. Heat semigroup Hölder difference bound & `mild_holder_half` -/

theorem norm_heat_sub_heat_le {p : Model} {d t₁ t₂ : ℝ} (hd : 0 < d) (ht₁ : 0 < t₁) (h : t₁ ≤ t₂) (u : X) :
    ‖heat p (d * t₂) u - heat p (d * t₁) u‖ ≤ (Real.sqrt (t₂ - t₁) / Real.sqrt t₁) * ‖u‖ := by
  have hd1 : 0 ≤ d * t₁ := (mul_pos hd ht₁).le
  have hd2 : 0 ≤ d * t₂ := (mul_pos hd (lt_of_lt_of_le ht₁ h)).le
  have hpt : ∀ j : ℕ, |heat p (d * t₂) u j - heat p (d * t₁) u j| ≤
      (Real.sqrt (t₂ - t₁) / Real.sqrt t₁) * |u j| := fun j => by
    rw [heat_apply p (d * t₂) hd2, heat_apply p (d * t₁) hd1, ← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hμ : 0 ≤ μ p j := mu_nonneg p j
    have hfac : Real.exp (-μ p j * (d * t₂)) - Real.exp (-μ p j * (d * t₁)) =
        -(Real.exp (-(d * μ p j * t₁)) * (1 - Real.exp (-(d * μ p j * (t₂ - t₁))))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    rw [hfac, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (mul_nonneg hd.le hμ) (sub_nonneg.mpr h)))))]
    calc Real.exp (-(d * μ p j * t₁)) * (1 - Real.exp (-(d * μ p j * (t₂ - t₁))))
        ≤ Real.exp (-(d * μ p j * t₁)) * Real.sqrt (d * μ p j * (t₂ - t₁)) :=
          mul_le_mul_of_nonneg_left (one_sub_exp_neg_le_sqrt (mul_nonneg (mul_nonneg hd.le hμ) (sub_nonneg.mpr h)))
            (Real.exp_pos _).le
      _ = (Real.sqrt (d * μ p j * t₁) * Real.exp (-(d * μ p j * t₁))) *
            (Real.sqrt (t₂ - t₁) / Real.sqrt t₁) := by
          rw [show d * μ p j * (t₂ - t₁) = (d * μ p j * t₁) * ((t₂ - t₁) / t₁) by field_simp [ht₁.ne'],
            Real.sqrt_mul (by nlinarith), Real.sqrt_div (sub_nonneg.mpr h)]; ring
      _ ≤ 1 * (Real.sqrt (t₂ - t₁) / Real.sqrt t₁) :=
          mul_le_mul_of_nonneg_right (sqrt_mul_exp_neg_le_one (by nlinarith)) (by positivity)
      _ = _ := one_mul _
  have hC_nn : 0 ≤ Real.sqrt (t₂ - t₁) / Real.sqrt t₁ := by positivity
  refine lp.norm_le_of_forall_sum_le (by simp) (mul_nonneg hC_nn (norm_nonneg u)) fun s => ?_
  calc ∑ j ∈ s, ‖(heat p (d * t₂) u - heat p (d * t₁) u) j‖ ^ (2 : ℝ)
      ≤ ∑ j ∈ s, ((Real.sqrt (t₂ - t₁) / Real.sqrt t₁) * |u j|) ^ (2 : ℝ) :=
        Finset.sum_le_sum fun j _ =>
          Real.rpow_le_rpow (abs_nonneg _) (hpt j) (by norm_num)
    _ = (Real.sqrt (t₂ - t₁) / Real.sqrt t₁) ^ (2 : ℝ) * ∑ j ∈ s, ‖u j‖ ^ (2 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
          rw [Real.mul_rpow hC_nn (abs_nonneg _), Real.norm_eq_abs]
    _ ≤ (Real.sqrt (t₂ - t₁) / Real.sqrt t₁) ^ (2 : ℝ) * ‖u‖ ^ (2 : ℝ) := by
        gcongr; exact lp.sum_rpow_le_norm_rpow (by simp) u s
    _ = ((Real.sqrt (t₂ - t₁) / Real.sqrt t₁) * ‖u‖) ^ (2 : ℝ) :=
        (Real.mul_rpow hC_nn (norm_nonneg u)).symm

private lemma integral_inv_sqrt_sub {a b : ℝ} (hab : a ≤ b) :
    ∫ r in a..b, (Real.sqrt (b - r))⁻¹ = 2 * Real.sqrt (b - a) := by
  by_cases heq : a = b
  · subst heq; simp
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hch := intervalIntegral.integral_comp_sub_left (f := fun u : ℝ => u ^ (-(1 / 2 : ℝ))) b (a := a) (b := b)
    simp only [sub_self] at hch
    have hpow := integral_rpow (a := (0 : ℝ)) (b := b - a) (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
    rw [show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      sub_zero, ← Real.sqrt_eq_rpow] at hpow
    calc ∫ r in a..b, (Real.sqrt (b - r))⁻¹
        = ∫ r in a..b, (b - r) ^ (-(1 / 2 : ℝ)) := intervalIntegral.integral_congr fun r hr => by
          rw [uIcc_of_le hab] at hr
          rw [Real.rpow_neg (sub_nonneg.mpr hr.2), Real.sqrt_eq_rpow]
      _ = ∫ u in (0 : ℝ)..(b - a), u ^ (-(1 / 2 : ℝ)) := hch
      _ = 2 * Real.sqrt (b - a) := by rw [hpow]; ring

theorem mild_holder_half_explicit {p : Model} {n : ℕ} {d s s₁ T M : ℝ} {y₀ : X} {b y : ℝ → X}
    (hd : 0 < d) (hs : s < s₁) (hs₁ : s₁ ≤ T) (hM : 0 ≤ M)
    (hm : mild p n d s (Ico s T) y₀ b y)
    (_hb_c : ContinuousOn b (Ico s T))
    (hb_bd : ∀ r ∈ Ico s T, ‖b r‖ ≤ M) :
    ∀ t₁ ∈ Ico s₁ T, ∀ t₂ ∈ Ico s₁ T, t₁ ≤ t₂ →
      ‖y t₂ - y t₁‖ ≤ ((Real.sqrt (s₁ - s))⁻¹ * ‖y₀‖ + 3 * M * Real.sqrt (T - s) + 1) * Real.sqrt (t₂ - t₁) := by
  set C := (Real.sqrt (s₁ - s))⁻¹ * ‖y₀‖ + 3 * M * Real.sqrt (T - s) + 1
  intro t₁ ht₁ t₂ ht₂ h12
  have h1s : s < t₁ := lt_of_lt_of_le hs ht₁.1
  have h2s : s < t₂ := lt_of_lt_of_le h1s h12
  obtain ⟨_, hi1, heq1⟩ := hm.2.2 t₁ ⟨h1s.le, ht₁.2⟩
  obtain ⟨_, hi2, heq2⟩ := hm.2.2 t₂ ⟨h2s.le, ht₂.2⟩
  dsimp only at hi1 hi2 heq1 heq2
  have hi2a : IntervalIntegrable (fun r => heat p (d * (t₂ - r)) (b r)) volume s t₁ :=
    hi2.mono_set (by rw [uIcc_of_le h1s.le, uIcc_of_le h2s.le]; exact Icc_subset_Icc_right h12)
  have hi2b : IntervalIntegrable (fun r => heat p (d * (t₂ - r)) (b r)) volume t₁ t₂ :=
    hi2.mono_set (by rw [uIcc_of_le h12, uIcc_of_le h2s.le]; exact Icc_subset_Icc_left h1s.le)
  have hdiff : y t₂ - y t₁ =
      (heat p (d * (t₂ - s)) y₀ - heat p (d * (t₁ - s)) y₀) +
      (∫ r in s..t₁, (heat p (d * (t₂ - r)) (b r) - heat p (d * (t₁ - r)) (b r))) +
      ∫ r in t₁..t₂, heat p (d * (t₂ - r)) (b r) := by
    rw [heq2, heq1, ← intervalIntegral.integral_add_adjacent_intervals hi2a hi2b,
      intervalIntegral.integral_sub hi2a hi1]; abel
  have h1 : ‖heat p (d * (t₂ - s)) y₀ - heat p (d * (t₁ - s)) y₀‖ ≤
      (Real.sqrt (s₁ - s))⁻¹ * ‖y₀‖ * Real.sqrt (t₂ - t₁) := by
    calc _ ≤ (Real.sqrt ((t₂ - s) - (t₁ - s)) / Real.sqrt (t₁ - s)) * ‖y₀‖ :=
          norm_heat_sub_heat_le hd (sub_pos.mpr h1s) (by linarith) y₀
      _ = (Real.sqrt (t₁ - s))⁻¹ * ‖y₀‖ * Real.sqrt (t₂ - t₁) := by
          rw [show (t₂ - s) - (t₁ - s) = t₂ - t₁ by ring, div_eq_inv_mul]; ring
      _ ≤ (Real.sqrt (s₁ - s))⁻¹ * ‖y₀‖ * Real.sqrt (t₂ - t₁) := by
          have hsq : Real.sqrt (s₁ - s) ≤ Real.sqrt (t₁ - s) := Real.sqrt_le_sqrt (by linarith [ht₁.1])
          have hinv : (Real.sqrt (t₁ - s))⁻¹ ≤ (Real.sqrt (s₁ - s))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr hs)) hsq
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (norm_nonneg y₀))
            (Real.sqrt_nonneg _)
  have h2 : ‖∫ r in s..t₁, (heat p (d * (t₂ - r)) (b r) - heat p (d * (t₁ - r)) (b r))‖ ≤
      2 * M * Real.sqrt (T - s) * Real.sqrt (t₂ - t₁) := by
    refine (intervalIntegral.norm_integral_le_integral_norm h1s.le).trans ?_
    have hdom_ii : IntervalIntegrable (fun r => M * Real.sqrt (t₂ - t₁) * (Real.sqrt (t₁ - r))⁻¹) volume s t₁ := by
      have hch := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := t₁ - s) (r := -(1 / 2 : ℝ))
        (by norm_num)).comp_sub_left t₁
      simp only [show t₁ - (t₁ - s) = s by ring] at hch
      have h1 : IntervalIntegrable (fun r => (t₁ - r) ^ (-(1 / 2 : ℝ))) volume s t₁ := by
        simpa [sub_zero] using hch.symm
      refine (h1.congr_ae ?_).const_mul _
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [uIoc_of_le h1s.le] at hr
      rw [Real.rpow_neg (sub_nonneg.mpr hr.2), Real.sqrt_eq_rpow]
    have hmono : ∫ r in s..t₁, ‖heat p (d * (t₂ - r)) (b r) - heat p (d * (t₁ - r)) (b r)‖ ≤
        ∫ r in s..t₁, M * Real.sqrt (t₂ - t₁) * (Real.sqrt (t₁ - r))⁻¹ := by
      rw [intervalIntegral.integral_of_le h1s.le, intervalIntegral.integral_of_le h1s.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine MeasureTheory.integral_mono_ae
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le h1s.le).mp (hi2a.sub hi1).norm).mono_set Ioo_subset_Ioc_self)
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le h1s.le).mp hdom_ii).mono_set Ioo_subset_Ioc_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hlt_r : r < t₁ := hr.2
      calc _ ≤ (Real.sqrt ((t₂ - r) - (t₁ - r)) / Real.sqrt (t₁ - r)) * ‖b r‖ :=
            norm_heat_sub_heat_le hd (sub_pos.mpr hlt_r) (by linarith) (b r)
        _ ≤ (Real.sqrt (t₂ - t₁) / Real.sqrt (t₁ - r)) * M := by
            rw [show (t₂ - r) - (t₁ - r) = t₂ - t₁ by ring]
            gcongr; exact hb_bd r ⟨hr.1.le, lt_trans hlt_r ht₁.2⟩
        _ = M * Real.sqrt (t₂ - t₁) * (Real.sqrt (t₁ - r))⁻¹ := by rw [div_eq_mul_inv]; ring
    calc _ ≤ ∫ r in s..t₁, M * Real.sqrt (t₂ - t₁) * (Real.sqrt (t₁ - r))⁻¹ := hmono
      _ = M * Real.sqrt (t₂ - t₁) * (2 * Real.sqrt (t₁ - s)) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_sub h1s.le]
      _ ≤ 2 * M * Real.sqrt (T - s) * Real.sqrt (t₂ - t₁) := by
          have : Real.sqrt (t₁ - s) ≤ Real.sqrt (T - s) := Real.sqrt_le_sqrt (by linarith [ht₁.2])
          have hnn : 0 ≤ M * Real.sqrt (t₂ - t₁) := mul_nonneg hM (Real.sqrt_nonneg _)
          nlinarith
  have h3 : ‖∫ r in t₁..t₂, heat p (d * (t₂ - r)) (b r)‖ ≤
      M * Real.sqrt (T - s) * Real.sqrt (t₂ - t₁) := by
    refine (intervalIntegral.norm_integral_le_integral_norm h12).trans ?_
    calc _ ≤ ∫ _ in t₁..t₂, M := intervalIntegral.integral_mono_on h12 hi2b.norm intervalIntegrable_const
          fun r hr => (norm_heat_le p (mul_nonneg hd.le (sub_nonneg.mpr hr.2)) (b r)).trans
            (hb_bd r ⟨by linarith [hr.1], lt_of_le_of_lt hr.2 ht₂.2⟩)
      _ = M * (t₂ - t₁) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ M * (Real.sqrt (T - s) * Real.sqrt (t₂ - t₁)) := by
          gcongr
          rw [← Real.sqrt_mul (by linarith [ht₁.2])]
          calc t₂ - t₁ = Real.sqrt ((t₂ - t₁) * (t₂ - t₁)) := by
                rw [Real.sqrt_mul_self (sub_nonneg.mpr h12)]
            _ ≤ Real.sqrt ((T - s) * (t₂ - t₁)) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith [ht₂.2]) (sub_nonneg.mpr h12))
      _ = _ := by ring
  rw [hdiff]
  calc _ ≤ ‖heat p (d * (t₂ - s)) y₀ - heat p (d * (t₁ - s)) y₀‖ +
          ‖∫ r in s..t₁, (heat p (d * (t₂ - r)) (b r) - heat p (d * (t₁ - r)) (b r))‖ +
          ‖∫ r in t₁..t₂, heat p (d * (t₂ - r)) (b r)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C * Real.sqrt (t₂ - t₁) := by
        dsimp only [C]; nlinarith [Real.sqrt_nonneg (t₂ - t₁)]

theorem mild_holder_half {p : Model} {n : ℕ} {d s s₁ T M : ℝ} {y₀ : X} {b y : ℝ → X}
    (hd : 0 < d) (hs : s < s₁) (hs₁ : s₁ ≤ T) (hM : 0 ≤ M)
    (hm : mild p n d s (Ico s T) y₀ b y)
    (hb_c : ContinuousOn b (Ico s T))
    (hb_bd : ∀ r ∈ Ico s T, ‖b r‖ ≤ M) :
    ∃ C > (0 : ℝ), ∀ t₁ ∈ Ico s₁ T, ∀ t₂ ∈ Ico s₁ T, t₁ ≤ t₂ →
      ‖y t₂ - y t₁‖ ≤ C * Real.sqrt (t₂ - t₁) :=
  ⟨_, by positivity, mild_holder_half_explicit hd hs hs₁ hM hm hb_c hb_bd⟩

/-! ### 4. Endpoint Laplacian & left derivative for Hölder forcing -/

private lemma integrableOn_sub_rpow_neg {s T α : ℝ} (hsT : s < T) (hα : 0 < α) :
    IntegrableOn (fun r : ℝ => (T - r) ^ (α - 1)) (Ioc s T) := by
  have hi : IntervalIntegrable (fun r : ℝ => (T - r) ^ (α - 1)) volume s T := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := T - s) (r := α - 1)
      (by linarith)).comp_sub_left T
    rw [show T - 0 = T by ring, show T - (T - s) = s by ring] at h
    exact h.symm
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hsT.le).mp hi


private lemma exp_neg_diff_le {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) :
    |Real.exp (-c * b) - Real.exp (-c * a)| ≤ a⁻¹ * (b - a) := by
  by_cases heq : a = b
  · subst heq; simp
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (-c * Real.exp (-c * x)) x :=
      fun x => (((hasDerivAt_id x).const_mul (-c)).exp).congr_deriv (by simp; ring)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => Real.exp (-c * t))
      (fun x => -c * Real.exp (-c * x)) hlt
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
    have hdiff : Real.exp (-c * b) - Real.exp (-c * a) = -c * Real.exp (-c * ξ) * (b - a) := by
      have := congrArg (· * (b - a)) hslope
      field_simp [(sub_pos.mpr hlt).ne'] at this
      simp only [show -c * ξ = -(c * ξ) by ring, show -c * b = -(c * b) by ring,
        show -c * a = -(c * a) by ring] at this ⊢
      linarith
    rw [hdiff, abs_mul, abs_mul, abs_neg, abs_of_nonneg hc, abs_of_pos (Real.exp_pos _),
      abs_of_pos (sub_pos.mpr hlt)]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hab)
    calc c * Real.exp (-c * ξ)
        ≤ c * Real.exp (-(c * a)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc
          nlinarith [hξ.1]
      _ = a⁻¹ * ((c * a) * Real.exp (-(c * a))) := by field_simp [ha.ne']
      _ ≤ a⁻¹ * 1 := mul_le_mul_of_nonneg_left (mul_exp_neg_le_one (mul_nonneg hc ha.le))
          (inv_nonneg.mpr ha.le)
      _ = a⁻¹ := mul_one _

private lemma heat_diff_quot_bound {p : Model} {d r T τ : ℝ} (hd : 0 < d)
    (hτr : τ < r) (hrT : r < T) (u : X) :
    ‖(T - r)⁻¹ • (heat p (d * (T - τ)) u - heat p (d * (r - τ)) u)‖ ≤
      (2 / (T - τ)) * ‖u‖ := by
  have hTr : 0 < T - r := sub_pos.mpr hrT
  have hrτ : 0 < r - τ := sub_pos.mpr hτr
  have hTτ : 0 < T - τ := by linarith
  have hpt : ∀ j : ℕ, |(T - r)⁻¹ * (heat p (d * (T - τ)) u j - heat p (d * (r - τ)) u j)| ≤
      (2 / (T - τ)) * |u j| := fun j => by
    have hμ : 0 ≤ μ p j := mu_nonneg p j
    rw [heat_apply p (d * (T - τ)) (mul_pos hd hTτ).le,
      heat_apply p (d * (r - τ)) (mul_pos hd hrτ).le, ← sub_mul, ← mul_assoc, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hb1 : |(T - r)⁻¹ * (Real.exp (-μ p j * (d * (T - τ))) - Real.exp (-μ p j * (d * (r - τ))))| ≤
        (r - τ)⁻¹ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hTr),
        show -μ p j * (d * (T - τ)) = -(d * μ p j) * (T - τ) by ring,
        show -μ p j * (d * (r - τ)) = -(d * μ p j) * (r - τ) by ring]
      have hmvt := exp_neg_diff_le (mul_nonneg hd.le hμ) hrτ (by linarith : r - τ ≤ T - τ)
      rw [show (T - τ) - (r - τ) = T - r by ring] at hmvt
      calc (T - r)⁻¹ * |Real.exp (-(d * μ p j) * (T - τ)) - Real.exp (-(d * μ p j) * (r - τ))|
          ≤ (T - r)⁻¹ * ((r - τ)⁻¹ * (T - r)) := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hTr.le)
        _ = (r - τ)⁻¹ := by field_simp [hTr.ne']
    have hb2 : |(T - r)⁻¹ * (Real.exp (-μ p j * (d * (T - τ))) - Real.exp (-μ p j * (d * (r - τ))))| ≤
        (T - r)⁻¹ := by
      have h1_le : Real.exp (-μ p j * (d * (T - τ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (mul_pos hd hTτ).le)
      have h2_le : Real.exp (-μ p j * (d * (r - τ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (mul_pos hd hrτ).le)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hTr)]
      exact (mul_le_mul_of_nonneg_left (by
        rw [abs_le]; constructor <;> linarith [Real.exp_pos (-μ p j * (d * (T - τ))), Real.exp_pos (-μ p j * (d * (r - τ)))])
        (inv_nonneg.mpr hTr.le)).trans_eq (mul_one _)
    by_cases hhalf : (T - τ) / 2 ≤ r - τ
    · exact hb1.trans ((inv_anti₀ (half_pos hTτ) hhalf).trans_eq (by field_simp [hTτ.ne']))
    · push Not at hhalf
      exact hb2.trans ((inv_anti₀ (half_pos hTτ) (by linarith : (T - τ) / 2 ≤ T - r)).trans_eq (by field_simp [hTτ.ne']))
  have hC_nn : 0 ≤ 2 / (T - τ) := by positivity
  refine lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg hC_nn (norm_nonneg u)) fun s => ?_
  calc ∑ j ∈ s, ‖((T - r)⁻¹ • (heat p (d * (T - τ)) u - heat p (d * (r - τ)) u)) j‖ ^ (2 : ℝ)
      ≤ ∑ j ∈ s, ((2 / (T - τ)) * |u j|) ^ (2 : ℝ) :=
        Finset.sum_le_sum fun j _ =>
          Real.rpow_le_rpow (abs_nonneg _) (hpt j) (by norm_num)
    _ = (2 / (T - τ)) ^ (2 : ℝ) * ∑ j ∈ s, ‖u j‖ ^ (2 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
          rw [Real.mul_rpow hC_nn (abs_nonneg _), Real.norm_eq_abs]
    _ ≤ (2 / (T - τ)) ^ (2 : ℝ) * ‖u‖ ^ (2 : ℝ) := by
        gcongr; exact lp.sum_rpow_le_norm_rpow (by norm_num) u s
    _ = ((2 / (T - τ)) * ‖u‖) ^ (2 : ℝ) := (Real.mul_rpow hC_nn (norm_nonneg u)).symm

private lemma hasDerivAt_heat_time {p : Model} {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (u : X) :
    HasDerivAt (fun τ => heat p (d * τ) u) (d • lapHeat p d t u) t := by
  have hdt : 0 < d * t := mul_pos hd ht
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  have hsum := summable_sq u
  have htend_u : Tendsto (fun n => ∑ i ∈ Finset.range n, (u i) ^ 2) atTop (𝓝 (∑' i, (u i) ^ 2)) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun j => sq_nonneg (u j)) (∑' i, (u i) ^ 2)).mp hsum.hasSum
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_u (((t / 8) * ε) ^ 2) (by positivity)
  have htail_u : ∑' j : ℕ, (u (j + N)) ^ 2 < ((t / 8) * ε) ^ 2 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, ← hsum.sum_add_tsum_nat_add N] at h1
    have hnn : 0 ≤ ∑' j : ℕ, (u (j + N)) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    rw [show ∑ i ∈ Finset.range N, (u i) ^ 2 - (∑ i ∈ Finset.range N, (u i) ^ 2 + ∑' i, (u (i + N)) ^ 2) =
      -(∑' i, (u (i + N)) ^ 2) by ring, abs_neg, abs_of_nonneg hnn] at h1
    exact h1
  have hcoord : ∀ j : ℕ, Tendsto
      (fun h : ℝ => h⁻¹ * (heat p (d * (t + h)) u j - heat p (d * t) u j) - d * lapHeat p d t u j)
      (𝓝[≠] 0) (𝓝 0) := fun j => by
    have hgd : HasDerivAt (fun τ : ℝ => Real.exp (-d * μ p j * τ) * u j)
        (d * (-μ p j * Real.exp (-d * μ p j * t) * u j)) t :=
      ((((hasDerivAt_id t).const_mul (-d * μ p j)).exp).mul_const (u j)).congr_deriv (by simp; ring)
    have hsub := (hasDerivAt_iff_tendsto_slope_zero.mp hgd).sub_const
      (d * (-μ p j * Real.exp (-d * μ p j * t) * u j))
    simp only [sub_self, smul_eq_mul] at hsub
    refine hsub.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show -(t / 2) < 0 by linarith) (half_pos ht))] with h hh
    have hth : 0 < d * (t + h) := mul_pos hd (by linarith [hh.1])
    rw [heat_apply p (d * (t + h)) hth.le, heat_apply p (d * t) hdt.le, lapHeat_apply hdt,
      show -μ p j * (d * (t + h)) = -d * μ p j * (t + h) by ring,
      show -μ p j * (d * t) = -d * μ p j * t by ring]
  have hfin_tend : ∀ M : ℕ, Tendsto (fun h : ℝ => ∑ j ∈ Finset.range M,
      (h⁻¹ * (heat p (d * (t + h)) u j - heat p (d * t) u j) - d * lapHeat p d t u j) ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      have := ih.add ((hcoord M).pow 2)
      simpa [Finset.sum_range_succ] using this
  have hfin : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ∑ j ∈ Finset.range N, (h⁻¹ * (heat p (d * (t + h)) u j - heat p (d * t) u j) - d * lapHeat p d t u j) ^ 2 <
        (ε / 2) ^ 2 :=
    (hfin_tend N).eventually (gt_mem_nhds (by positivity))
  have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < t / 2 :=
    Filter.Eventually.mono (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (half_pos ht))) fun h hh => by
      simpa [Metric.mem_ball, Real.dist_eq] using hh
  filter_upwards [hfin, hsmall] with h hhf hhs
  rw [dist_eq_norm]
  set v : X := h⁻¹ • (heat p (d * (t + h)) u - heat p (d * t) u) - d • lapHeat p d t u
  have hth_pos : 0 < t + h := by linarith [(abs_lt.mp hhs).1]
  have hv_sq : ‖v‖ ^ 2 < ε ^ 2 := by
    have hnorm_sq : ‖v‖ ^ 2 = ∑' j : ℕ, (v j) ^ 2 := by
      have := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ENNReal).toReal) v
      simpa [Real.norm_eq_abs, sq_abs] using this
    rw [hnorm_sq, ← (summable_sq v).sum_add_tsum_nat_add N]
    have hpt_bd : ∀ j : ℕ, |v j| ≤ (4 / t) * |u j| := fun j => by
      have hμ : 0 ≤ μ p j := mu_nonneg p j
      have hlap_bd : |d * lapHeat p d t u j| ≤ (2 / t) * |u j| := by
        rw [lapHeat_apply hdt, ← mul_assoc, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [← mul_assoc, abs_mul, abs_mul, abs_neg, abs_of_pos hd, abs_of_nonneg hμ, abs_of_pos (Real.exp_pos _),
          show -d * μ p j * t = -(d * μ p j * t) by ring]
        calc d * μ p j * Real.exp (-(d * μ p j * t))
            = t⁻¹ * ((d * μ p j * t) * Real.exp (-(d * μ p j * t))) := by field_simp [ht.ne']
          _ ≤ t⁻¹ * 1 := mul_le_mul_of_nonneg_left (mul_exp_neg_le_one (by nlinarith)) (inv_nonneg.mpr ht.le)
          _ ≤ 2 / t := by rw [mul_one, show (2 : ℝ) / t = 2 * t⁻¹ by ring]; linarith [inv_pos.mpr ht]
      have hsl_bd : |h⁻¹ * (heat p (d * (t + h)) u j - heat p (d * t) u j)| ≤ (2 / t) * |u j| := by
        rw [heat_apply p (d * (t + h)) (mul_pos hd hth_pos).le, heat_apply p (d * t) hdt.le,
          ← sub_mul, ← mul_assoc, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_mul, abs_inv]
        by_cases hh0 : h = 0
        · simp [hh0]; positivity
        · have ha_pos : 0 < t / 2 := half_pos ht
          have hmvt : |Real.exp (-μ p j * (d * (t + h))) - Real.exp (-μ p j * (d * t))| ≤
              (2 / t) * |h| := by
            rw [show -μ p j * (d * (t + h)) = -(d * μ p j) * (t + h) by ring,
              show -μ p j * (d * t) = -(d * μ p j) * t by ring]
            rcases le_total t (t + h) with hle | hge
            · have h1 := exp_neg_diff_le (mul_nonneg hd.le hμ) ht hle
              rw [show (t + h) - t = h by ring] at h1
              rw [abs_of_nonneg (by linarith : 0 ≤ h)]
              exact h1.trans (mul_le_mul_of_nonneg_right (by
                rw [show (2 : ℝ) / t = 2 * t⁻¹ by ring]; linarith [inv_pos.mpr ht]) (by linarith))
            · have h1 := exp_neg_diff_le (mul_nonneg hd.le hμ) hth_pos hge
              have hneg : h < 0 := lt_of_le_of_ne (by linarith) hh0
              rw [abs_sub_comm, show t - (t + h) = -h by ring] at h1
              rw [abs_of_neg hneg]
              exact h1.trans (mul_le_mul_of_nonneg_right (by
                calc (t + h)⁻¹ ≤ (t / 2)⁻¹ := inv_anti₀ ha_pos (by linarith [(abs_lt.mp hhs).1])
                  _ = 2 / t := by field_simp [ht.ne']) (by linarith))
          calc |h|⁻¹ * |Real.exp (-μ p j * (d * (t + h))) - Real.exp (-μ p j * (d * t))|
              ≤ |h|⁻¹ * ((2 / t) * |h|) := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg h))
            _ = 2 / t := by field_simp [abs_ne_zero.mpr hh0]
      change |h⁻¹ * (heat p (d * (t + h)) u j - heat p (d * t) u j) - d * lapHeat p d t u j| ≤ _
      calc |h⁻¹ * (heat p (d * (t + h)) u j - heat p (d * t) u j) - d * lapHeat p d t u j|
          ≤ |h⁻¹ * (heat p (d * (t + h)) u j - heat p (d * t) u j)| + |d * lapHeat p d t u j| := abs_sub _ _
        _ ≤ (2 / t) * |u j| + (2 / t) * |u j| := add_le_add hsl_bd hlap_bd
        _ = (4 / t) * |u j| := by ring
    have htail_v : ∑' j : ℕ, (v (j + N)) ^ 2 ≤ (4 / t) ^ 2 * ∑' j : ℕ, (u (j + N)) ^ 2 := by
      have hs_v := (summable_sq v).comp_injective (add_left_injective N)
      have hs_u := (summable_sq u).comp_injective (add_left_injective N)
      rw [← tsum_mul_left]
      exact hs_v.tsum_le_tsum (fun j => by
        have h1 := hpt_bd (j + N)
        have hsq : |v (j + N)| ^ 2 ≤ (4 / t * |u (j + N)|) ^ 2 := by
          nlinarith [abs_nonneg (v (j + N)), abs_nonneg (u (j + N)), h1]
        simpa [mul_pow, sq_abs] using hsq) (hs_u.mul_left _)
    have hcancel : (4 / t) ^ 2 * ((t / 8) * ε) ^ 2 = (ε / 2) ^ 2 := by field_simp [ht.ne']; ring
    have htail_lt : ∑' j : ℕ, (v (j + N)) ^ 2 < (ε / 2) ^ 2 :=
      lt_of_le_of_lt htail_v (by rw [← hcancel]; exact mul_lt_mul_of_pos_left htail_u (by positivity))
    have hfin_eq : ∑ j ∈ Finset.range N, (v j) ^ 2 = ∑ j ∈ Finset.range N,
        (h⁻¹ * (heat p (d * (t + h)) u j - heat p (d * t) u j) - d * lapHeat p d t u j) ^ 2 := rfl
    nlinarith [hhf, htail_lt, hfin_eq]
  nlinarith [norm_nonneg v]

private lemma heat_map_add (p : Model) {s : ℝ} (hs : 0 ≤ s) (u v : X) :
    heat p s (u + v) = heat p s u + heat p s v := by
  ext j; rw [heat_apply p s hs, lp.coeFn_add, Pi.add_apply, lp.coeFn_add, Pi.add_apply,
    heat_apply p s hs, heat_apply p s hs]; ring

private lemma heat_map_sub (p : Model) {s : ℝ} (hs : 0 ≤ s) (u v : X) :
    heat p s (u - v) = heat p s u - heat p s v := by
  ext j; rw [heat_apply p s hs, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply,
    heat_apply p s hs, heat_apply p s hs]; ring

private lemma intervalIntegrable_coord {f : ℝ → X} {a b : ℝ} (j : ℕ)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun r => f r j) volume a b :=
  let L := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma mild_lap_coord {p : Model} {n : ℕ} {d s T : ℝ} {y₀ : X} {b y : ℝ → X}
    (hd : 0 < d) (hsT : s < T)
    (hm : mild p n d s (Icc s T) y₀ b y)
    (hlap_ii : IntervalIntegrable (fun r => lapHeat p d (T - r) (b r - b T)) volume s T) (j : ℕ) :
    let V := d • lapHeat p d (T - s) y₀ +
      d • (∫ r in s..T, lapHeat p d (T - r) (b r - b T)) +
      heat p (d * (T - s)) (b T)
    (d⁻¹ • (V - b T)) j = -μ p j * y T j := by
  intro V
  have hTs : 0 < T - s := sub_pos.mpr hsT
  have hdt_s : 0 < d * (T - s) := mul_pos hd hTs
  obtain ⟨_, hint_T, heq_T⟩ := hm.2.2 T ⟨hsT.le, le_rfl⟩
  dsimp only at hint_T heq_T
  by_cases hμ0 : μ p j = 0
  · have hV_j : V j = b T j := by
      simp only [V, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        lapHeat_apply hdt_s, hμ0, neg_zero, zero_mul, mul_zero, zero_add]
      have h0int : (∫ r in s..T, lapHeat p d (T - r) (b r - b T)) j = 0 := by
        change (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j) (∫ r in s..T, lapHeat p d (T - r) (b r - b T)) = 0
        rw [← (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j).intervalIntegral_comp_comm hlap_ii,
          intervalIntegral.integral_of_le hsT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_).trans
          (MeasureTheory.integral_zero ℝ ℝ)
        change lapHeat p d (T - r) (b r - b T) j = 0
        rw [lapHeat_apply (mul_pos hd (sub_pos.mpr hr.2)), hμ0]; ring
      rw [h0int, mul_zero, zero_add, heat_apply p (d * (T - s)) hdt_s.le, hμ0]; simp
    simp only [lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hμ0,
      zero_mul, hV_j, sub_self, mul_zero, neg_zero]
  · have hμ_pos : 0 < μ p j := lt_of_le_of_ne (mu_nonneg p j) (Ne.symm hμ0)
    have hconst_int : ∫ r in s..T, heat p (d * (T - r)) (b T) j =
        (d * μ p j)⁻¹ * (1 - Real.exp (-d * μ p j * (T - s))) * b T j := by
      have h1 : ∀ r ∈ uIoc s T, heat p (d * (T - r)) (b T) j =
          Real.exp (-d * μ p j * (T - r)) * b T j := fun r hr => by
        rw [uIoc_of_le hsT.le] at hr
        rw [heat_apply p (d * (T - r)) (mul_nonneg hd.le (sub_nonneg.mpr hr.2)),
          show -μ p j * (d * (T - r)) = -d * μ p j * (T - r) by ring]
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ h1), intervalIntegral.integral_mul_const]
      have hch := intervalIntegral.integral_comp_sub_left
        (f := fun u : ℝ => Real.exp (-d * μ p j * u)) T (a := s) (b := T)
      simp only [sub_self] at hch
      rw [hch]
      have hd_ant : ∀ u ∈ uIcc (0 : ℝ) (T - s),
          HasDerivAt (fun x : ℝ => -(d * μ p j)⁻¹ * Real.exp (-d * μ p j * x))
            (Real.exp (-d * μ p j * u)) u := fun u _ =>
        ((((hasDerivAt_id u).const_mul (-d * μ p j)).exp).const_mul (-(d * μ p j)⁻¹)).congr_deriv
          (by simp; field_simp [(mul_pos hd hμ_pos).ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ant
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      simp only [mul_zero, Real.exp_zero, mul_one]; ring
    have hbT_ii : IntervalIntegrable (fun r => heat p (d * (T - r)) (b T)) volume s T :=
      (continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun _ (hr : _ ∈ Icc s T) => mul_nonneg hd.le (sub_nonneg.mpr hr.2)) continuousOn_const).intervalIntegrable_of_Icc hsT.le
    have hyT_j : y T j = heat p (d * (T - s)) y₀ j +
        (∫ r in s..T, heat p (d * (T - r)) (b r - b T) j) +
        (∫ r in s..T, heat p (d * (T - r)) (b T) j) := by
      let L : X →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j
      have hc := congrArg L heq_T
      rw [map_add, ← L.intervalIntegral_comp_comm hint_T] at hc
      change L (y T) = L (heat p (d * (T - s)) y₀) + ∫ r in s..T, L (heat p (d * (T - r)) (b r)) at hc
      have h1_ii : IntervalIntegrable (fun r => L (heat p (d * (T - r)) (b r - b T))) volume s T :=
        (intervalIntegrable_coord j (hint_T.sub hbT_ii)).congr fun r hr => by
          rw [uIoc_of_le hsT.le] at hr
          have hsub := heat_map_sub p (mul_nonneg hd.le (sub_nonneg.mpr hr.2)) (b r) (b T)
          exact congrArg L hsub.symm
      have h2_ii : IntervalIntegrable (fun r => L (heat p (d * (T - r)) (b T))) volume s T :=
        intervalIntegrable_coord j hbT_ii
      have hsplit : ∫ r in s..T, L (heat p (d * (T - r)) (b r)) =
          (∫ r in s..T, L (heat p (d * (T - r)) (b r - b T))) +
          ∫ r in s..T, L (heat p (d * (T - r)) (b T)) := by
        rw [← intervalIntegral.integral_add h1_ii h2_ii]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le hsT.le] at hr
        have hadd := heat_map_add p (mul_nonneg hd.le (sub_nonneg.mpr hr.2)) (b r - b T) (b T)
        rw [sub_add_cancel] at hadd
        rw [hadd, map_add]
      change L (y T) = (L (heat p (d * (T - s)) y₀) +
          ∫ r in s..T, L (heat p (d * (T - r)) (b r - b T))) +
        ∫ r in s..T, L (heat p (d * (T - r)) (b T))
      rw [hc, hsplit, ← add_assoc]
    have hV_j : V j = -d * μ p j * heat p (d * (T - s)) y₀ j +
        (-d * μ p j) * (∫ r in s..T, heat p (d * (T - r)) (b r - b T) j) +
        heat p (d * (T - s)) (b T) j := by
      simp only [V, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : d * lapHeat p d (T - s) y₀ j = -d * μ p j * heat p (d * (T - s)) y₀ j := by
        rw [lapHeat_apply hdt_s, heat_apply p (d * (T - s)) hdt_s.le,
          show -μ p j * (d * (T - s)) = -d * μ p j * (T - s) by ring]; ring
      have h2 : d * (∫ r in s..T, lapHeat p d (T - r) (b r - b T)) j =
          (-d * μ p j) * ∫ r in s..T, heat p (d * (T - r)) (b r - b T) j := by
        change d * (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j) (∫ r in s..T, lapHeat p d (T - r) (b r - b T)) = _
        rw [← (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j).intervalIntegral_comp_comm hlap_ii,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le hsT.le, intervalIntegral.integral_of_le hsT.le,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        have hdt_r : 0 < d * (T - r) := mul_pos hd (sub_pos.mpr hr.2)
        change d * lapHeat p d (T - r) (b r - b T) j = -d * μ p j * heat p (d * (T - r)) (b r - b T) j
        rw [lapHeat_apply hdt_r, heat_apply p (d * (T - r)) hdt_r.le,
          show -μ p j * (d * (T - r)) = -d * μ p j * (T - r) by ring]; ring
      rw [h1, h2]
    have hhbT : heat p (d * (T - s)) (b T) j = Real.exp (-d * μ p j * (T - s)) * b T j := by
      rw [heat_apply p (d * (T - s)) hdt_s.le, show -μ p j * (d * (T - s)) = -d * μ p j * (T - s) by ring]
    rw [lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      hyT_j, hconst_int, hV_j, hhbT]
    field_simp [hd.ne', hμ_pos.ne']; ring

private lemma mild_deriv_p2_tendsto {p : Model} {d s T α C_h : ℝ} {b : ℝ → X}
    (hd : 0 < d) (hsT : s < T) (hα0 : 0 < α) (hC_h : 0 ≤ C_h)
    (hb_c : ContinuousOn b (Icc s T))
    (hb_h : ∀ r ∈ Icc s T, ‖b r - b T‖ ≤ C_h * (T - r) ^ α) :
    Tendsto (fun r => ∫ τ in Ioc s T, (Ioc s r).indicator
      (fun τ => (T - r)⁻¹ • (heat p (d * (T - τ)) (b τ - b T) - heat p (d * (r - τ)) (b τ - b T))) τ)
      (𝓝[<] T) (𝓝 (d • ∫ τ in s..T, lapHeat p d (T - τ) (b τ - b T))) := by
  have hnhds : 𝓝[Iic T \ {T}] T = 𝓝[<] T := by rw [Set.Iic_sdiff_right]
  have hIoo : ∀ᶠ r in 𝓝[<] T, r ∈ Ioo s T :=
    Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds hsT)) self_mem_nhdsWithin
  rw [← intervalIntegral.integral_smul, intervalIntegral.integral_of_le hsT.le]
  refine tendsto_integral_filter_of_dominated_convergence (fun τ : ℝ => 2 * C_h * (T - τ) ^ (α - 1)) ?_ ?_ ?_ ?_
  · filter_upwards [hIoo] with r hr
    have hbc_r : ContinuousOn (fun τ : ℝ => b τ - b T) (Ioc s r) :=
      (hb_c.sub continuousOn_const).mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2.le))
    have hc1 : ContinuousOn (fun τ : ℝ => heat p (d * (T - τ)) (b τ - b T)) (Ioc s r) :=
      continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun τ hτ => mul_nonneg hd.le (sub_nonneg.mpr (hτ.2.trans hr.2.le))) hbc_r
    have hc2 : ContinuousOn (fun τ : ℝ => heat p (d * (r - τ)) (b τ - b T)) (Ioc s r) :=
      continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun τ hτ => mul_nonneg hd.le (sub_nonneg.mpr hτ.2)) hbc_r
    have hm_ind : AEStronglyMeasurable
        (fun τ : ℝ => (T - r)⁻¹ • (heat p (d * (T - τ)) (b τ - b T) - heat p (d * (r - τ)) (b τ - b T)))
        ((volume.restrict (Ioc s T)).restrict (Ioc s r)) := by
      rw [Measure.restrict_restrict measurableSet_Ioc,
        Ioc_inter_Ioc, max_self, min_eq_left hr.2.le]
      exact ((continuousOn_const (c := (T - r)⁻¹)).smul (hc1.sub hc2)).aestronglyMeasurable measurableSet_Ioc
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr hm_ind
  · filter_upwards [hIoo] with r hr
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    by_cases hmem : τ ∈ Ioc s r
    · rw [Set.indicator_of_mem hmem]
      have hTτ : 0 < T - τ := sub_pos.mpr hτ.2
      by_cases heq : τ = r
      · subst heq
        calc ‖(T - τ)⁻¹ • (heat p (d * (T - τ)) (b τ - b T) - heat p (d * (τ - τ)) (b τ - b T))‖
            ≤ (T - τ)⁻¹ * (‖heat p (d * (T - τ)) (b τ - b T)‖ + ‖heat p (d * (τ - τ)) (b τ - b T)‖) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hTτ)]
              exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hTτ.le)
          _ ≤ (T - τ)⁻¹ * (2 * ‖b τ - b T‖) := by
              gcongr; linarith [norm_heat_le p (mul_pos hd hTτ).le (b τ - b T),
                norm_heat_le p (by simp : 0 ≤ d * (τ - τ)) (b τ - b T)]
          _ ≤ (T - τ)⁻¹ * (2 * (C_h * (T - τ) ^ α)) := by
              gcongr; exact hb_h τ ⟨hτ.1.le, hτ.2.le⟩
          _ = 2 * C_h * (T - τ) ^ (α - 1) := by
              rw [show (T - τ) ^ (α - 1) = (T - τ) ^ α * (T - τ)⁻¹ by
                rw [Real.rpow_sub hTτ, Real.rpow_one, div_eq_mul_inv]]; ring
      · have hτr : τ < r := lt_of_le_of_ne hmem.2 heq
        calc _ ≤ (2 / (T - τ)) * ‖b τ - b T‖ := heat_diff_quot_bound hd hτr hr.2 _
          _ ≤ (2 / (T - τ)) * (C_h * (T - τ) ^ α) :=
              mul_le_mul_of_nonneg_left (hb_h τ ⟨hτ.1.le, hτ.2.le⟩) (by positivity)
          _ = 2 * C_h * (T - τ) ^ (α - 1) := by
              rw [show (T - τ) ^ (α - 1) = (T - τ) ^ α * (T - τ)⁻¹ by
                rw [Real.rpow_sub hTτ, Real.rpow_one, div_eq_mul_inv]]; ring
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)
  · exact (integrableOn_sub_rpow_neg hsT hα0).const_mul (2 * C_h)
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hτT : τ < T := hτ.2
    have hev_τ : ∀ᶠ r in 𝓝[<] T, r ∈ Ioo τ T :=
      Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds hτT)) self_mem_nhdsWithin
    have hsub_τ : HasDerivAt (fun r : ℝ => r - τ) 1 T := by
      simpa using (hasDerivAt_id T).sub_const τ
    have hht_τ : HasDerivAt (fun u : ℝ => heat p (d * u) (b τ - b T)) (d • lapHeat p d (T - τ) (b τ - b T)) (T - τ) :=
      hasDerivAt_heat_time (p := p) hd (sub_pos.mpr hτT) (b τ - b T)
    have hd_τ : HasDerivWithinAt (fun r : ℝ => heat p (d * (r - τ)) (b τ - b T))
        (d • lapHeat p d (T - τ) (b τ - b T)) (Iic T) T := by
      have hc : HasDerivAt (fun r : ℝ => heat p (d * (r - τ)) (b τ - b T))
          (d • lapHeat p d (T - τ) (b τ - b T)) T := by
        have h := HasDerivAt.scomp T hht_τ hsub_τ
        rw [one_smul] at h; exact h
      exact hc.hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope, hnhds] at hd_τ
    exact hd_τ.congr' (by
      filter_upwards [hev_τ] with r hr
      have hmem_τ : τ ∈ Ioc s r := ⟨hτ.1, hr.1.le⟩
      rw [Set.indicator_of_mem hmem_τ, slope_def_module,
        show (r - T)⁻¹ = -(T - r)⁻¹ by rw [← neg_sub T r, inv_neg], neg_smul, ← smul_neg, neg_sub])

theorem mild_lap_and_deriv_of_holder {p : Model} {n : ℕ} {d s T α C_h : ℝ} {y₀ : X} {b y : ℝ → X}
    (hd : 0 < d) (hsT : s < T) (hα0 : 0 < α) (_hα1 : α ≤ 1) (hC_h : 0 ≤ C_h)
    (hm : mild p n d s (Icc s T) y₀ b y)
    (hb_c : ContinuousOn b (Icc s T))
    (hb_h : ∀ r ∈ Icc s T, ‖b r - b T‖ ≤ C_h * (T - r) ^ α) :
    let V := d • lapHeat p d (T - s) y₀ +
      d • (∫ r in s..T, lapHeat p d (T - r) (b r - b T)) +
      heat p (d * (T - s)) (b T)
    IntervalIntegrable (fun r => lapHeat p d (T - r) (b r - b T)) volume s T ∧
    lap p (y T) (d⁻¹ • (V - b T)) ∧
    HasDerivWithinAt y V (Iic T) T := by
  intro V
  have hTs : 0 < T - s := sub_pos.mpr hsT
  have hlap_int : IntegrableOn (fun r => lapHeat p d (T - r) (b r - b T)) (Ioc s T) := by
    have hmeas_oo : AEStronglyMeasurable (fun r => lapHeat p d (T - r) (b r - b T)) (volume.restrict (Ioo s T)) :=
      (continuousOn_lapHeat_apply_pair hd (continuousOn_const.sub continuousOn_id)
        (fun _ (hr : _ ∈ Ioo s T) => sub_pos.mpr hr.2)
        ((hb_c.sub continuousOn_const).mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
    have hmeas : AEStronglyMeasurable (fun r => lapHeat p d (T - r) (b r - b T)) (volume.restrict (Ioc s T)) := by
      rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ((integrableOn_sub_rpow_neg hsT hα0).const_mul (d⁻¹ * C_h)).mono' hmeas ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hTr : 0 < T - r := sub_pos.mpr hr.2
    calc ‖lapHeat p d (T - r) (b r - b T)‖
        ≤ (d * (T - r))⁻¹ * ‖b r - b T‖ := norm_lapHeat_apply_le (mul_pos hd hTr) _
      _ ≤ (d * (T - r))⁻¹ * (C_h * (T - r) ^ α) :=
          mul_le_mul_of_nonneg_left (hb_h r ⟨hr.1.le, hr.2.le⟩) (inv_nonneg.mpr (mul_pos hd hTr).le)
      _ = d⁻¹ * C_h * (T - r) ^ (α - 1) := by
          rw [mul_inv, show (T - r) ^ (α - 1) = (T - r) ^ α * (T - r)⁻¹ by
            rw [Real.rpow_sub hTr, Real.rpow_one, div_eq_mul_inv]]; ring
  have hlap_ii : IntervalIntegrable (fun r => lapHeat p d (T - r) (b r - b T)) volume s T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hsT.le).mpr hlap_int
  have hlap_T : lap p (y T) (d⁻¹ • (V - b T)) := fun j => mild_lap_coord hd hsT hm hlap_ii j
  have hderiv : HasDerivWithinAt y V (Iic T) T := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hnhds : 𝓝[Iic T \ {T}] T = 𝓝[<] T := by rw [Set.Iic_sdiff_right]
    rw [hnhds]
    have hIoo : ∀ᶠ r in 𝓝[<] T, r ∈ Ioo s T :=
      Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds hsT)) self_mem_nhdsWithin
    let p1 : ℝ → X := fun r => (T - r)⁻¹ • (heat p (d * (T - s)) y₀ - heat p (d * (r - s)) y₀)
    let p2 : ℝ → X := fun r => ∫ τ in Ioc s T, (Ioc s r).indicator
      (fun τ => (T - r)⁻¹ • (heat p (d * (T - τ)) (b τ - b T) - heat p (d * (r - τ)) (b τ - b T))) τ
    let p3a : ℝ → X := fun r => (T - r)⁻¹ • ∫ τ in r..T, heat p (d * (T - τ)) (b τ - b T)
    let p3b : ℝ → X := fun r => (T - r)⁻¹ • ((∫ u in (0 : ℝ)..(T - s), heat p (d * u) (b T)) -
      ∫ u in (0 : ℝ)..(r - s), heat p (d * u) (b T))
    have ht1 : Tendsto p1 (𝓝[<] T) (𝓝 (d • lapHeat p d (T - s) y₀)) := by
      have hsub : HasDerivAt (fun r : ℝ => r - s) 1 T := by
        simpa using (hasDerivAt_id T).sub_const s
      have hht : HasDerivAt (fun τ : ℝ => heat p (d * τ) y₀) (d • lapHeat p d (T - s) y₀) (T - s) :=
        hasDerivAt_heat_time (p := p) hd hTs y₀
      have hcomp : HasDerivAt (fun r : ℝ => heat p (d * (r - s)) y₀) (d • lapHeat p d (T - s) y₀) T := by
        have h := HasDerivAt.scomp T hht hsub
        rw [one_smul] at h; exact h
      have hw := hcomp.hasDerivWithinAt (s := Iic T)
      rw [hasDerivWithinAt_iff_tendsto_slope, hnhds] at hw
      exact hw.congr' (by
        filter_upwards [hIoo] with r _
        simp only [p1, slope_def_module, show (r - T)⁻¹ = -(T - r)⁻¹ by rw [← neg_sub T r, inv_neg],
          neg_smul, ← smul_neg, neg_sub])
    have ht2 := mild_deriv_p2_tendsto (p := p) hd hsT hα0 hC_h hb_c hb_h
    have ht3a : Tendsto p3a (𝓝[<] T) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by
          have hc : ContinuousAt (fun r : ℝ => C_h * (T - r) ^ α) T :=
            continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hα0.le))
          have h0 : C_h * (T - T) ^ α = 0 := by simp [Real.zero_rpow hα0.ne']
          exact h0 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [hIoo] with r hr
      have hTr : 0 < T - r := sub_pos.mpr hr.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hTr)]
      have hi_r : IntervalIntegrable (fun τ => heat p (d * (T - τ)) (b τ - b T)) volume r T :=
        (continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
          (fun _ (hτ : _ ∈ Icc r T) => mul_nonneg hd.le (sub_nonneg.mpr hτ.2))
          ((hb_c.sub continuousOn_const).mono (Icc_subset_Icc_left hr.1.le))).intervalIntegrable_of_Icc hr.2.le
      calc (T - r)⁻¹ * ‖∫ τ in r..T, heat p (d * (T - τ)) (b τ - b T)‖
          ≤ (T - r)⁻¹ * ∫ τ in r..T, ‖heat p (d * (T - τ)) (b τ - b T)‖ :=
            mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hr.2.le) (inv_nonneg.mpr hTr.le)
        _ ≤ (T - r)⁻¹ * ∫ _ in r..T, C_h * (T - r) ^ α :=
            mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hr.2.le hi_r.norm intervalIntegrable_const
              fun τ hτ => (norm_heat_le p (mul_nonneg hd.le (sub_nonneg.mpr hτ.2)) _).trans
                ((hb_h τ ⟨by linarith [hr.1, hτ.1], hτ.2⟩).trans
                  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hτ.2) (by linarith [hτ.1]) hα0.le) hC_h)))
              (inv_nonneg.mpr hTr.le)
        _ = C_h * (T - r) ^ α := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hTr.ne']
    have ht3b : Tendsto p3b (𝓝[<] T) (𝓝 (heat p (d * (T - s)) (b T))) := by
      let f_ext : ℝ → X := fun u => heat p (d * max u 0) (b T)
      have hf_ext_c : Continuous f_ext :=
        continuousOn_univ.mp <|
          continuousOn_heat_apply_pair p
            (continuousOn_const.mul (continuousOn_id.sup continuousOn_const))
            (fun u _ => mul_nonneg hd.le (le_max_right u 0))
            continuousOn_const
      let F_bT : ℝ → X := fun r => ∫ u in (0 : ℝ)..(r - s), f_ext u
      have hF_d : HasDerivAt F_bT (heat p (d * (T - s)) (b T)) T := by
        have hg_d : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, f_ext u) (f_ext (T - s)) (T - s) :=
          intervalIntegral.integral_hasDerivAt_right
            (hf_ext_c.intervalIntegrable 0 (T - s))
            (hf_ext_c.stronglyMeasurableAtFilter volume (𝓝 (T - s)))
            hf_ext_c.continuousAt
        have hval : f_ext (T - s) = heat p (d * (T - s)) (b T) := by
          simp [f_ext, max_eq_left hTs.le]
        rw [hval] at hg_d
        exact (hg_d.scomp T ((hasDerivAt_id T).sub_const s)).congr_deriv (one_smul ℝ _)
      have hFw := hF_d.hasDerivWithinAt (s := Iic T)
      rw [hasDerivWithinAt_iff_tendsto_slope, hnhds] at hFw
      refine hFw.congr' ?_
      filter_upwards [hIoo] with r hr
      have hrs : 0 ≤ r - s := sub_nonneg.mpr hr.1.le
      have hI1 : ∫ u in (0 : ℝ)..(T - s), f_ext u = ∫ u in (0 : ℝ)..(T - s), heat p (d * u) (b T) :=
        intervalIntegral.integral_congr fun u hu => by
          rw [uIcc_of_le hTs.le] at hu; simp [f_ext, max_eq_left hu.1]
      have hI2 : ∫ u in (0 : ℝ)..(r - s), f_ext u = ∫ u in (0 : ℝ)..(r - s), heat p (d * u) (b T) :=
        intervalIntegral.integral_congr fun u hu => by
          rw [uIcc_of_le hrs] at hu; simp [f_ext, max_eq_left hu.1]
      simp only [p3b, F_bT, hI1, hI2, slope_def_module,
        show (r - T)⁻¹ = -(T - r)⁻¹ by rw [← neg_sub T r, inv_neg], neg_smul, ← smul_neg, neg_sub]
    have hsum := ((ht1.add ht2).add ht3a).add ht3b
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hIoo] with r hr
    obtain ⟨_, hi_T, heq_T⟩ := hm.2.2 T ⟨hsT.le, le_rfl⟩
    obtain ⟨_, hi_r, heq_r⟩ := hm.2.2 r ⟨hr.1.le, hr.2.le⟩
    dsimp only at hi_T hi_r heq_T heq_r
    have hch_T : ∫ τ in s..T, heat p (d * (T - τ)) (b T) = ∫ u in (0 : ℝ)..(T - s), heat p (d * u) (b T) := by
      simpa [sub_self] using intervalIntegral.integral_comp_sub_left
        (f := fun u : ℝ => heat p (d * u) (b T)) T (a := s) (b := T)
    have hch_r : ∫ τ in s..r, heat p (d * (r - τ)) (b T) = ∫ u in (0 : ℝ)..(r - s), heat p (d * u) (b T) := by
      simpa [sub_self] using intervalIntegral.integral_comp_sub_left
        (f := fun u : ℝ => heat p (d * u) (b T)) r (a := s) (b := r)
    have hbT_T : IntervalIntegrable (fun τ => heat p (d * (T - τ)) (b T)) volume s T :=
      (continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun _ (hτ : _ ∈ Icc s T) => mul_nonneg hd.le (sub_nonneg.mpr hτ.2)) continuousOn_const).intervalIntegrable_of_Icc hsT.le
    have hbT_r : IntervalIntegrable (fun τ => heat p (d * (r - τ)) (b T)) volume s r :=
      (continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun _ (hτ : _ ∈ Icc s r) => mul_nonneg hd.le (sub_nonneg.mpr hτ.2)) continuousOn_const).intervalIntegrable_of_Icc hr.1.le
    have hd_T : IntervalIntegrable (fun τ => heat p (d * (T - τ)) (b τ - b T)) volume s T :=
      (hi_T.sub hbT_T).congr fun τ hτ => by
        rw [uIoc_of_le hsT.le] at hτ
        exact (heat_map_sub p (mul_nonneg hd.le (sub_nonneg.mpr hτ.2)) (b τ) (b T)).symm
    have hd_r : IntervalIntegrable (fun τ => heat p (d * (r - τ)) (b τ - b T)) volume s r :=
      (hi_r.sub hbT_r).congr fun τ hτ => by
        rw [uIoc_of_le hr.1.le] at hτ
        exact (heat_map_sub p (mul_nonneg hd.le (sub_nonneg.mpr hτ.2)) (b τ) (b T)).symm
    have hd_Ta := hd_T.mono_set (by rw [uIcc_of_le hr.1.le, uIcc_of_le hsT.le]; exact Icc_subset_Icc_right hr.2.le)
    have hd_Tb := hd_T.mono_set (by rw [uIcc_of_le hr.2.le, uIcc_of_le hsT.le]; exact Icc_subset_Icc_left hr.1.le)
    have hp2_eq : p2 r = (T - r)⁻¹ • ((∫ τ in s..r, heat p (d * (T - τ)) (b τ - b T)) -
        ∫ τ in s..r, heat p (d * (r - τ)) (b τ - b T)) := by
      dsimp only [p2]
      rw [MeasureTheory.integral_indicator measurableSet_Ioc, MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
        Ioc_inter_Ioc, max_self, min_eq_left hr.2.le, ← intervalIntegral.integral_of_le hr.1.le,
        intervalIntegral.integral_smul, intervalIntegral.integral_sub hd_Ta hd_r]
    change (p1 r + p2 r) + p3a r + p3b r = slope y T r
    rw [hp2_eq, slope_def_module, show (r - T)⁻¹ = -(T - r)⁻¹ by rw [← neg_sub T r, inv_neg], neg_smul, ← smul_neg, neg_sub]
    dsimp only [p1, p3a, p3b]
    rw [heq_T, heq_r, ← hch_T, ← hch_r]
    have h1_eq : ∫ τ in s..T, heat p (d * (T - τ)) (b τ) =
        (∫ τ in s..r, heat p (d * (T - τ)) (b τ - b T)) +
        (∫ τ in r..T, heat p (d * (T - τ)) (b τ - b T)) +
        ∫ τ in s..T, heat p (d * (T - τ)) (b T) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hd_Ta hd_Tb, ← intervalIntegral.integral_add hd_T hbT_T]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le hsT.le] at hτ
      have hadd := heat_map_add p (mul_nonneg hd.le (sub_nonneg.mpr hτ.2)) (b τ - b T) (b T)
      rw [sub_add_cancel] at hadd; exact hadd
    have h2_eq : ∫ τ in s..r, heat p (d * (r - τ)) (b τ) =
        (∫ τ in s..r, heat p (d * (r - τ)) (b τ - b T)) +
        ∫ τ in s..r, heat p (d * (r - τ)) (b T) := by
      rw [← intervalIntegral.integral_add hd_r hbT_r]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le hr.1.le] at hτ
      have hadd := heat_map_add p (mul_nonneg hd.le (sub_nonneg.mpr hτ.2)) (b τ - b T) (b T)
      rw [sub_add_cancel] at hadd; exact hadd
    rw [h1_eq, h2_eq]; simp only [← smul_add]; congr 1; abel
  exact ⟨hlap_ii, hlap_T, hderiv⟩

end FoldExit.PDE
