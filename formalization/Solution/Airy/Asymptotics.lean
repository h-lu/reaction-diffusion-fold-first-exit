module

public import Statement
public import Solution.Canard.AiryNormalization
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Standard Airy function, exact Laplace integral, and large-argument asymptotics

Connects the reused `LongestPeriod.Airy.ai` to `FoldExit.airyOK` and proves the
exact DLMF 9.7.5–9.7.6 leading asymptotics and sharp remainder bounds needed
for the inner layer (5.5), integrability of `airyIntegrand`, and pole limit `C_A`
(6.1)–(6.3).
-/

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Real
set_option autoImplicit false

namespace FoldExit.AiryAsymp

open LongestPeriod.Airy

/-- Standard Airy datum matching `FoldExit.airyOK`. -/
def standardAiry : FoldExit.Airy := ⟨ai, -alphaOne⟩

theorem standardAiry_ok : FoldExit.airyOK standardAiry := by
  refine ⟨fun s => ⟨ai_equation.first s, ai_equation.second s⟩, ?_, ai_decay, ?_, ?_, ?_, ?_⟩
  · simpa [standardAiry, initialAi] using ai_zero
  · change 0 < -alphaOne; linarith [first_zero.2]
  · simp [standardAiry]; exact first_zero.1.1
  · have hpos : 0 < deriv ai alphaOne := by
      have hunit := canonical.unit
      have hroot : root canonical.value = alphaOne := rfl
      have h1 := canonical.equation.root_simple hunit
      rw [hroot] at h1
      rw [ai_deriv]
      exact mul_pos initial_positive h1
    simpa [standardAiry] using hpos.ne'
  · intro s hs
    have hs' : root canonical.value < s := by simpa [standardAiry, alphaOne] using hs
    have hpos := canonical.positive_above hs'
    simp only [standardAiry, ai]
    exact mul_pos initial_positive hpos

/-! ### Sharp Riccati asymptotics for `u(z) = -ai'(z) / ai(z)` on `z > 0` -/

/-- The logarithmic derivative `-ai'(z) / ai(z)`. -/
def logRate (z : ℝ) : ℝ := -deriv ai z / ai z

/-- The remainder after subtracting the first two asymptotic terms. -/
def rateRem (z : ℝ) : ℝ := logRate z - Real.sqrt z - (4 * z)⁻¹

theorem ai_pos_of_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 < ai z :=
  mul_pos initial_positive (canonical.positive z hz)

theorem logRate_eq_canonical {z : ℝ} :
    logRate z = -canonical.slope z / canonical.value z := by
  have hi : initialAi ≠ 0 := initial_positive.ne'
  show -deriv ai z / ai z = -canonical.slope z / canonical.value z
  rw [ai_deriv, ai]
  field_simp [hi]

theorem hasDerivAt_logRate {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt logRate (logRate z ^ 2 - z) z := by
  have hpos : ai z ≠ 0 := (ai_pos_of_nonneg hz).ne'
  have h := (ai_equation.second z).neg.div (ai_equation.first z) hpos
  apply h.congr_deriv
  simp only [logRate, Pi.neg_apply]
  field_simp [hpos]
  ring

theorem logRate_lower {z : ℝ} (hz : 0 ≤ z) : Real.sqrt z ≤ logRate z := by
  rw [logRate_eq_canonical]
  exact canonical.rate_lower hz

theorem logRate_upper {z : ℝ} (hz : 1 ≤ z) : logRate z ≤ Real.sqrt (z + 1) := by
  rw [logRate_eq_canonical]
  exact canonical.rate_upper hz

theorem hasDerivAt_rateRem {z : ℝ} (hz : 0 < z) :
    HasDerivAt rateRem ((2 * Real.sqrt z + (2 * z)⁻¹ + rateRem z) * rateRem z + 5 / (16 * z ^ 2)) z := by
  have h1 := hasDerivAt_logRate hz.le
  have h2 := Real.hasDerivAt_sqrt hz.ne'
  have h3 : HasDerivAt (fun x : ℝ => (4 * x)⁻¹) (-(4 * z ^ 2)⁻¹) z := by
    have h4 : HasDerivAt (fun x : ℝ => 4 * x) 4 z := by
      simpa using (hasDerivAt_id' z).const_mul (4 : ℝ)
    apply (h4.inv (by positivity)).congr_deriv
    field_simp [hz.ne']
  apply ((h1.sub h2).sub h3).congr_deriv
  set r := Real.sqrt z
  have hsq : r ^ 2 = z := Real.sq_sqrt hz.le
  have hspos : 0 < r := Real.sqrt_pos_of_pos hz
  unfold rateRem
  change logRate z ^ 2 - z - 1 / (2 * r) - -(4 * z ^ 2)⁻¹ =
    (2 * r + (2 * z)⁻¹ + (logRate z - r - (4 * z)⁻¹)) * (logRate z - r - (4 * z)⁻¹) + 5 / (16 * z ^ 2)
  rw [← hsq]
  field_simp [hspos.ne']
  ring

theorem tendsto_rateRem_atTop : Tendsto rateRem atTop (𝓝 0) := by
  have hupper : Tendsto (fun z : ℝ => Real.sqrt (z + 1) - Real.sqrt z) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun z : ℝ => (Real.sqrt z)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun z : ℝ => 1 / z) atTop (𝓝 0) := tendsto_id.const_div_atTop 1
      have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp h1
      rw [Real.sqrt_zero] at h2
      refine h2.congr fun z => ?_
      change Real.sqrt (1 / z) = (Real.sqrt z)⁻¹
      rw [one_div, Real.sqrt_inv]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
      exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      have hmul : (Real.sqrt (z + 1) - Real.sqrt z) * (Real.sqrt (z + 1) + Real.sqrt z) = 1 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ z + 1 by linarith), Real.sq_sqrt hz.le]
      have hpos : 0 < Real.sqrt z := Real.sqrt_pos_of_pos hz
      rw [← one_div, le_div_iff₀ hpos]
      nlinarith [hmul, sub_nonneg.mpr (Real.sqrt_le_sqrt (show z ≤ z + 1 by linarith)),
        Real.sqrt_nonneg (z + 1)]
  have hinv : Tendsto (fun z : ℝ => (4 * z)⁻¹) atTop (𝓝 0) := by
    refine (tendsto_id.const_div_atTop (1 / 4 : ℝ)).congr fun z => ?_
    simp only [id_eq, div_eq_mul_inv, one_mul, mul_inv]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hinv.neg)
    (by simpa using hupper.sub hinv) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [show -(z⁻¹ * 4⁻¹) = -(4 * z)⁻¹ by ring]
    unfold rateRem; linarith [logRate_lower hz.le]
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    rw [show z⁻¹ * 4⁻¹ = (4 * z)⁻¹ by ring]
    unfold rateRem; linarith [logRate_upper hz]

/-- Sharp two-sided bound on the Riccati remainder:
`-5 / (32 * z^(5/2)) ≤ rateRem z ≤ 0` for all `z > 0`. -/
theorem rateRem_bounds {z : ℝ} (hz : 0 < z) :
    -(5 / (32 * z ^ (5 / 2 : ℝ))) ≤ rateRem z ∧ rateRem z ≤ 0 := by
  let p : ℝ → ℝ := fun x => 2 * Real.sqrt x + (2 * x)⁻¹ + rateRem x
  have hp_contAt : ∀ x > 0, ContinuousAt p x := by
    intro x hx
    have hdiff := (hasDerivAt_rateRem hx).continuousAt
    have hs : ContinuousAt Real.sqrt x := Real.continuous_sqrt.continuousAt
    have hi : ContinuousAt (fun y : ℝ => (2 * y)⁻¹) x := by
      exact (continuousAt_id.const_mul (2 : ℝ)).inv₀ (by linarith : 2 * x ≠ 0)
    exact ((hs.const_mul 2).add hi).add hdiff
  have hp_cont : ContinuousOn p (Ici z) :=
    fun x hx => (hp_contAt x (lt_of_lt_of_le hz hx)).continuousWithinAt
  have hp_ge : ∀ x ≥ z, 2 * Real.sqrt z ≤ p x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hz hx
    have hl := logRate_lower hxpos.le
    have h1 : 2 * Real.sqrt x + (4 * x)⁻¹ ≤ p x := by
      unfold p rateRem
      have : (2 * x)⁻¹ - (4 * x)⁻¹ = (4 * x)⁻¹ := by field_simp [hxpos.ne']; ring
      linarith
    have h2 : 2 * Real.sqrt z ≤ 2 * Real.sqrt x := by gcongr
    linarith [show (0 : ℝ) ≤ (4 * x)⁻¹ by positivity]
  let E : ℝ → ℝ := fun x => Real.exp (-(∫ t in z..x, p t))
  have hE_pos : ∀ x, 0 < E x := fun x => Real.exp_pos _
  have hE_deriv : ∀ x ≥ z, HasDerivAt E (-p x * E x) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hz hx
    have hint : IntervalIntegrable p volume z x :=
      (hp_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx
    have hmeas : StronglyMeasurableAtFilter p (𝓝 x) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
        (fun y hy => (hp_contAt y hy).continuousWithinAt) x hxpos
    have hI := intervalIntegral.integral_hasDerivAt_right hint hmeas (hp_contAt x hxpos)
    apply (hI.neg.exp).congr_deriv
    change Real.exp (-(∫ t in z..x, p t)) * -p x = -p x * Real.exp (-(∫ t in z..x, p t))
    ring
  have hE_le : ∀ x ≥ z, E x ≤ Real.exp (-(2 * Real.sqrt z * (x - z))) := by
    intro x hx
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    have h1 : ∫ t in z..x, (2 * Real.sqrt z) ≤ ∫ t in z..x, p t :=
      intervalIntegral.integral_mono_on hx intervalIntegrable_const
        ((hp_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx)
        (fun t ht => hp_ge t ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hED_deriv : ∀ x ≥ z, HasDerivAt (fun t => E t * rateRem t)
      (E x * (5 / (16 * x ^ 2))) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hz hx
    apply ((hE_deriv x hx).mul (hasDerivAt_rateRem hxpos)).congr_deriv
    change (-p x * E x) * rateRem x + E x * (p x * rateRem x + 5 / (16 * x ^ 2)) =
      E x * (5 / (16 * x ^ 2))
    ring
  have hED_mono : MonotoneOn (fun t => E t * rateRem t) (Ici z) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici z)
      (fun x hx => (hED_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hED_deriv x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hz (interior_subset hx)
    positivity
  have hED_tendsto : Tendsto (fun t => E t * rateRem t) atTop (𝓝 0) := by
    have hE_bdd : Tendsto E atTop (𝓝 0) := by
      have harg : Tendsto (fun x : ℝ => -(2 * Real.sqrt z * (x - z))) atTop atBot := by
        have hpos : 0 < 2 * Real.sqrt z := by positivity
        have h1 : Tendsto (fun x : ℝ => 2 * Real.sqrt z * (x - z)) atTop atTop :=
          (tendsto_id.atTop_add (tendsto_const_nhds (x := -z))).const_mul_atTop hpos
        exact tendsto_neg_atTop_atBot.comp h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (Real.tendsto_exp_atBot.comp harg) ?_ ?_
      · exact Eventually.of_forall fun x => (hE_pos x).le
      · filter_upwards [eventually_ge_atTop z] with x hx
        exact hE_le x hx
    simpa using hE_bdd.mul tendsto_rateRem_atTop
  have hEz : E z = 1 := by simp [E]
  have hle_zero : rateRem z ≤ 0 := by
    have h := ge_of_tendsto hED_tendsto ((eventually_ge_atTop z).mono fun x hx =>
      hED_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx)
    simpa [hEz] using h
  have hge_bound : ∀ R ≥ z, E R * rateRem R - 5 / (32 * z ^ (5 / 2 : ℝ)) ≤ rateRem z := by
    intro R hR
    have hcont_int : ContinuousOn (fun t => E t * (5 / (16 * t ^ 2))) (Icc z R) := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hz hx.1
      have hEc : ContinuousAt E x := (hE_deriv x hx.1).continuousAt
      have hfc : ContinuousAt (fun t : ℝ => 5 / (16 * t ^ 2)) x :=
        continuousAt_const.div ((continuousAt_id.pow 2).const_mul 16) (by positivity)
      exact (hEc.mul hfc).continuousWithinAt
    have hftc : ∫ t in z..R, E t * (5 / (16 * t ^ 2)) = E R * rateRem R - E z * rateRem z :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hED_deriv x (by rw [uIcc_of_le hR] at hx; exact hx.1))
        (hcont_int.intervalIntegrable_of_Icc hR)
    have hbound_int : ∫ t in z..R, E t * (5 / (16 * t ^ 2)) ≤
        ∫ t in z..R, Real.exp (-(2 * Real.sqrt z * (t - z))) * (5 / (16 * z ^ 2)) := by
      apply intervalIntegral.integral_mono_on hR (hcont_int.intervalIntegrable_of_Icc hR)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro x hx
      have h1 := hE_le x hx.1
      have h2 : 5 / (16 * x ^ 2) ≤ 5 / (16 * z ^ 2) := by
        gcongr; exact hx.1
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hval : ∫ t in z..R, Real.exp (-(2 * Real.sqrt z * (t - z))) * (5 / (16 * z ^ 2)) ≤
        5 / (32 * z ^ (5 / 2 : ℝ)) := by
      have hc : 0 < 2 * Real.sqrt z := by positivity
      let ant : ℝ → ℝ := fun t => -Real.exp (-(2 * Real.sqrt z * (t - z))) / (2 * Real.sqrt z)
      have hant : ∀ x ∈ uIcc z R, HasDerivAt ant (Real.exp (-(2 * Real.sqrt z * (x - z)))) x := by
        intro x _
        have hlin : HasDerivAt (fun t : ℝ => -(2 * Real.sqrt z * (t - z))) (-(2 * Real.sqrt z)) x := by
          apply (((hasDerivAt_id x).sub_const z).const_mul (2 * Real.sqrt z)).neg.congr_deriv
          ring
        apply ((hlin.exp.neg).div_const (2 * Real.sqrt z)).congr_deriv
        field_simp [hc.ne']
      have hint_exp : ∫ t in z..R, Real.exp (-(2 * Real.sqrt z * (t - z))) =
          (1 - Real.exp (-(2 * Real.sqrt z * (R - z)))) / (2 * Real.sqrt z) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hant (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp [ant]; ring
      rw [intervalIntegral.integral_mul_const, hint_exp]
      have h1 : (1 - Real.exp (-(2 * Real.sqrt z * (R - z)))) / (2 * Real.sqrt z) ≤
          1 / (2 * Real.sqrt z) := by
        gcongr
        linarith [Real.exp_pos (-(2 * Real.sqrt z * (R - z)))]
      calc (1 - Real.exp (-(2 * Real.sqrt z * (R - z)))) / (2 * Real.sqrt z) * (5 / (16 * z ^ 2))
          ≤ 1 / (2 * Real.sqrt z) * (5 / (16 * z ^ 2)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 5 / (32 * z ^ (5 / 2 : ℝ)) := by
            have hzpow : Real.sqrt z * z ^ 2 = z ^ (5 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast z 2, ← Real.rpow_add hz]
              norm_num
            rw [← hzpow]; ring
    rw [hEz, one_mul] at hftc
    linarith [hftc, hbound_int, hval]
  refine ⟨?_, hle_zero⟩
  have hlim : Tendsto (fun R => E R * rateRem R - 5 / (32 * z ^ (5 / 2 : ℝ))) atTop
      (𝓝 (-(5 / (32 * z ^ (5 / 2 : ℝ))))) := by
    simpa using hED_tendsto.sub_const (5 / (32 * z ^ (5 / 2 : ℝ)))
  exact le_of_tendsto hlim ((eventually_ge_atTop z).mono hge_bound)

/-! ### Exact real Laplace integral for `ai` on `z > 0` -/

/-- Integrand of the real Laplace representation of `Ai(z)`. -/
def laplaceKer (z s : ℝ) : ℝ :=
  Real.exp (-s - z ^ 3 / (9 * s)) * s ^ (-(2 / 3 : ℝ))

/-- The scaled real Laplace integral equal to `Ai(z)` for `z > 0`. -/
def aiLaplace (z : ℝ) : ℝ :=
  ((3 : ℝ) ^ (-(1 / 6 : ℝ)) / (2 * Real.pi)) * ∫ s in Ioi (0 : ℝ), laplaceKer z s

/-- First `z`-derivative kernel of `laplaceKer`. -/
def laplaceKer1 (z s : ℝ) : ℝ :=
  -(z ^ 2 / (3 * s)) * laplaceKer z s

/-- Second `z`-derivative kernel of `laplaceKer`. -/
def laplaceKer2 (z s : ℝ) : ℝ :=
  (-(2 * z / (3 * s)) + z ^ 4 / (9 * s ^ 2)) * laplaceKer z s

theorem laplaceKer_nonneg (z : ℝ) {s : ℝ} (hs : 0 < s) : 0 ≤ laplaceKer z s := by
  unfold laplaceKer
  positivity

theorem continuousAt_laplaceKer (z : ℝ) {s : ℝ} (hs : 0 < s) : ContinuousAt (laplaceKer z) s := by
  unfold laplaceKer
  have h1 : ContinuousAt (fun t : ℝ => -t - z ^ 3 / (9 * t)) s :=
    continuousAt_id.neg.sub (continuousAt_const.div (continuousAt_id.const_mul 9) (by linarith : 9 * s ≠ 0))
  exact (Real.continuous_exp.continuousAt.comp h1).mul (Real.continuousAt_rpow_const _ _ (Or.inl hs.ne'))

theorem continuousAt_laplaceKer1 (z : ℝ) {s : ℝ} (hs : 0 < s) : ContinuousAt (laplaceKer1 z) s := by
  unfold laplaceKer1
  have h1 : ContinuousAt (fun t : ℝ => -(z ^ 2 / (3 * t))) s :=
    (continuousAt_const.div (continuousAt_id.const_mul 3) (by linarith : 3 * s ≠ 0)).neg
  exact h1.mul (continuousAt_laplaceKer z hs)

theorem continuousAt_laplaceKer2 (z : ℝ) {s : ℝ} (hs : 0 < s) : ContinuousAt (laplaceKer2 z) s := by
  unfold laplaceKer2
  have h1 : ContinuousAt (fun t : ℝ => -(2 * z / (3 * t)) + z ^ 4 / (9 * t ^ 2)) s :=
    (continuousAt_const.div (continuousAt_id.const_mul 3) (by linarith : 3 * s ≠ 0)).neg.add
      (continuousAt_const.div ((continuousAt_id.pow 2).const_mul 9) (by positivity))
  exact h1.mul (continuousAt_laplaceKer z hs)

theorem am_gm_exp {z s : ℝ} (hz : 0 < z) (hs : 0 < s) :
    (2 / 3 : ℝ) * z ^ (3 / 2 : ℝ) ≤ s + z ^ 3 / (9 * s) := by
  have hsq : 0 ≤ (Real.sqrt s - z ^ (3 / 2 : ℝ) / (3 * Real.sqrt s)) ^ 2 := sq_nonneg _
  have hs_sq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hz_sq : (z ^ (3 / 2 : ℝ)) ^ 2 = z ^ 3 := by
    rw [← Real.rpow_mul_natCast hz.le]
    norm_num
  have hsp : 0 < Real.sqrt s := Real.sqrt_pos_of_pos hs
  have hexp : (Real.sqrt s - z ^ (3 / 2 : ℝ) / (3 * Real.sqrt s)) ^ 2 =
      s + z ^ 3 / (9 * s) - (2 / 3 : ℝ) * z ^ (3 / 2 : ℝ) := by
    field_simp [hsp.ne']
    rw [hs_sq]
    linear_combination 9 * s * hz_sq
  linarith

theorem laplaceKer_le_exp_bound {z s : ℝ} (hz : 0 < z) (hs : 0 < s) :
    laplaceKer z s ≤ Real.exp (-(1 / 3 : ℝ) * z ^ (3 / 2 : ℝ)) *
      (Real.exp (-s / 2) * s ^ (-(2 / 3 : ℝ))) := by
  unfold laplaceKer
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs.le _)
  apply Real.exp_le_exp.mpr
  have h := am_gm_exp hz hs
  have hpos_t : 0 ≤ z ^ 3 / (9 * s) := by positivity
  linarith

theorem integrableOn_exp_rpow (a : ℝ) (ha : 0 < a) (p : ℝ) (hp : -1 < p) :
    IntegrableOn (fun s : ℝ => Real.exp (-a * s) * s ^ p) (Ioi 0) := by
  have hγ : 0 < p + 1 := by linarith
  have h0 : IntegrableOn (fun s : ℝ => Real.exp (-s) * s ^ (p + 1 - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hγ
  have h0' : IntegrableOn (fun s : ℝ => Real.exp (-s) * s ^ p) (Ioi 0) := by
    simpa [add_sub_cancel_right] using h0
  have h1 : IntegrableOn (fun s : ℝ => Real.exp (-(a * s)) * (a * s) ^ p) (Ioi 0) :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff (fun t => Real.exp (-t) * t ^ p) 0 ha).mpr
      (by simpa [mul_zero] using h0')
  have h2 : IntegrableOn (fun s : ℝ => a ^ (-p) * (Real.exp (-(a * s)) * (a * s) ^ p)) (Ioi 0) :=
    h1.const_mul (a ^ (-p))
  refine IntegrableOn.congr_fun h2 ?_ measurableSet_Ioi
  intro s hs
  dsimp only
  have hs0 : 0 ≤ s := le_of_lt hs
  rw [Real.mul_rpow ha.le hs0]
  have hinv : a ^ (-p) * a ^ p = 1 := by
    rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
  simp only [neg_mul]
  calc a ^ (-p) * (Real.exp (-(a * s)) * (a ^ p * s ^ p))
      = (a ^ (-p) * a ^ p) * (Real.exp (-(a * s)) * s ^ p) := by ring
    _ = Real.exp (-(a * s)) * s ^ p := by rw [hinv, one_mul]

theorem integrableOn_inv_pow_mul_laplaceKer {z : ℝ} (hz : 0 < z) (k : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ (-(k : ℝ)) * laplaceKer z s) (Ioi 0) := by
  have hdom : IntegrableOn (fun s : ℝ =>
      Real.exp (-s / 2) * (Real.exp (-z ^ 3 / (9 * s)) * s ^ (-(k : ℝ) - 2 / 3))) (Ioi 0) := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit]
    have hcont : ∀ s > (0 : ℝ), ContinuousAt (fun t : ℝ =>
        Real.exp (-t / 2) * (Real.exp (-z ^ 3 / (9 * t)) * t ^ (-(k : ℝ) - 2 / 3))) s := by
      intro s hs
      have h1 : ContinuousAt (fun t : ℝ => Real.exp (-t / 2)) s :=
        Real.continuous_exp.continuousAt.comp (continuousAt_id.neg.div_const 2)
      have h2 : ContinuousAt (fun t : ℝ => Real.exp (-z ^ 3 / (9 * t))) s :=
        Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div (continuousAt_id.const_mul 9) (by linarith : 9 * s ≠ 0))
      exact h1.mul (h2.mul (Real.continuousAt_rpow_const _ _ (Or.inl hs.ne')))
    refine IntegrableOn.union ?_ ?_
    · let c : ℝ := z ^ 3 / 9
      have hc : 0 < c := by positivity
      let m : ℕ := k + 1
      have hbdd : ∀ s ∈ Ioc (0 : ℝ) 1,
          |Real.exp (-s / 2) * (Real.exp (-z ^ 3 / (9 * s)) * s ^ (-(k : ℝ) - 2 / 3))| ≤
            (m.factorial : ℝ) / c ^ m := by
        intro s hs
        have hpos_s : 0 < s := hs.1
        rw [abs_of_nonneg (by positivity)]
        have he1 : Real.exp (-s / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
        have hsm : s ^ (-(k : ℝ) - 2 / 3) ≤ s ^ (-(m : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_ge hpos_s hs.2
          push_cast [m]; linarith
        have hpow : (c / s) ^ m / (m.factorial : ℝ) ≤ Real.exp (c / s) :=
          Real.pow_div_factorial_le_exp (c / s) (by positivity) m
        have hmul : Real.exp (-(c / s)) * s ^ (-(m : ℝ)) ≤ (m.factorial : ℝ) / c ^ m := by
          have h1 : Real.exp (-(c / s)) = (Real.exp (c / s))⁻¹ := Real.exp_neg _
          have h2 : s ^ (-(m : ℝ)) = (s ^ m)⁻¹ := by
            rw [Real.rpow_neg hpos_s.le, Real.rpow_natCast]
          rw [h1, h2]
          have hc_pos : 0 < c ^ m := pow_pos hc m
          have hs_pos : 0 < s ^ m := pow_pos hpos_s m
          have hpos_p : 0 < (c / s) ^ m / (m.factorial : ℝ) := by positivity
          have hinv : (Real.exp (c / s))⁻¹ ≤ ((c / s) ^ m / (m.factorial : ℝ))⁻¹ :=
            inv_anti₀ hpos_p hpow
          calc (Real.exp (c / s))⁻¹ * (s ^ m)⁻¹
              ≤ ((c / s) ^ m / (m.factorial : ℝ))⁻¹ * (s ^ m)⁻¹ :=
                mul_le_mul_of_nonneg_right hinv (by positivity)
            _ = (m.factorial : ℝ) / c ^ m := by
                rw [div_pow]; field_simp [hc_pos.ne', hs_pos.ne']
        have hceq : -z ^ 3 / (9 * s) = -(c / s) := by simp [c]; ring
        rw [hceq]
        calc Real.exp (-s / 2) * (Real.exp (-(c / s)) * s ^ (-(k : ℝ) - 2 / 3))
            ≤ 1 * (Real.exp (-(c / s)) * s ^ (-(m : ℝ))) := by gcongr
          _ ≤ (m.factorial : ℝ) / c ^ m := by simpa using hmul
      refine IntegrableOn.of_bound (by simp)
        (ContinuousOn.aestronglyMeasurable (fun s hs => (hcont s hs.1).continuousWithinAt) measurableSet_Ioc)
        ((m.factorial : ℝ) / c ^ m) ?_
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => by
        simpa [Real.norm_eq_abs] using hbdd s hs
    · have hdom2 : IntegrableOn (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * s) * s ^ (0 : ℝ)) (Ioi 1) :=
        (integrableOn_exp_rpow (1 / 2) (by norm_num) 0 (by norm_num)).mono_set
          (Ioi_subset_Ioi zero_le_one)
      refine hdom2.mono'
        (ContinuousOn.aestronglyMeasurable (fun s hs => (hcont s (zero_lt_one.trans hs)).continuousWithinAt) measurableSet_Ioi)
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
      have hs' : 0 < s := zero_lt_one.trans hs
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_zero, mul_one]
      have he1 : Real.exp (-z ^ 3 / (9 * s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      have hsp : s ^ (-(k : ℝ) - 2 / 3) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hs.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hmul : Real.exp (-z ^ 3 / (9 * s)) * s ^ (-(k : ℝ) - 2 / 3) ≤ 1 := by
        nlinarith [he1, hsp, Real.exp_pos (-z ^ 3 / (9 * s)),
          Real.rpow_pos_of_pos hs' (-(k : ℝ) - 2 / 3)]
      rw [show -s / 2 = -(1 / 2 : ℝ) * s by ring]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hmul
  refine hdom.mono'
    (ContinuousOn.aestronglyMeasurable (fun s hs =>
      ((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hs))).mul (continuousAt_laplaceKer z hs)).continuousWithinAt)
      measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
  have hs' : 0 < s := hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs'.le _) (laplaceKer_nonneg z hs'))]
  have hsplit : Real.exp (-s - z ^ 3 / (9 * s)) ≤
      Real.exp (-s / 2) * Real.exp (-z ^ 3 / (9 * s)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : 0 ≤ z ^ 3 / (9 * s) := by positivity
    linarith [show -z ^ 3 / (9 * s) = -(z ^ 3 / (9 * s)) by ring]
  have hpow : s ^ (-(k : ℝ)) * s ^ (-(2 / 3 : ℝ)) = s ^ (-(k : ℝ) - 2 / 3) := by
    rw [← Real.rpow_add hs']; congr 1
  unfold laplaceKer
  calc s ^ (-(k : ℝ)) * (Real.exp (-s - z ^ 3 / (9 * s)) * s ^ (-(2 / 3 : ℝ)))
      = Real.exp (-s - z ^ 3 / (9 * s)) * (s ^ (-(k : ℝ)) * s ^ (-(2 / 3 : ℝ))) := by ring
    _ = Real.exp (-s - z ^ 3 / (9 * s)) * s ^ (-(k : ℝ) - 2 / 3) := by rw [hpow]
    _ ≤ (Real.exp (-s / 2) * Real.exp (-z ^ 3 / (9 * s))) * s ^ (-(k : ℝ) - 2 / 3) := by
        exact mul_le_mul_of_nonneg_right hsplit (Real.rpow_nonneg hs'.le _)
    _ = Real.exp (-s / 2) * (Real.exp (-z ^ 3 / (9 * s)) * s ^ (-(k : ℝ) - 2 / 3)) := by ring

theorem aiLaplace_deriv1 {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x => ∫ s in Ioi (0 : ℝ), laplaceKer x s)
      (∫ s in Ioi (0 : ℝ), laplaceKer1 z s) z := by
  let a := z / 2
  let b := z + 1
  have ha : 0 < a := by positivity
  have hmem : Ioo a b ∈ 𝓝 z := Ioo_mem_nhds (by change z / 2 < z; linarith) (by change z < z + 1; linarith)
  let bound : ℝ → ℝ := fun s => (b ^ 2 / 3) * (s ^ (-(1 : ℝ)) * laplaceKer a s)
  have hb_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_inv_pow_mul_laplaceKer ha 1).const_mul (b ^ 2 / 3) |>
      fun h => IntegrableOn.congr_fun h (fun s _ => by simp [bound]) measurableSet_Ioi
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := laplaceKer)
    (F' := laplaceKer1) hmem ?_ ?_ ?_ ?_ hb_int ?_).2
  · exact Eventually.of_forall fun x => ContinuousOn.aestronglyMeasurable
      (fun s hs => (continuousAt_laplaceKer x hs).continuousWithinAt) measurableSet_Ioi
  · exact IntegrableOn.congr_fun (integrableOn_inv_pow_mul_laplaceKer hz 0)
      (fun s _ => by simp) measurableSet_Ioi
  · exact ContinuousOn.aestronglyMeasurable
      (fun s hs => (continuousAt_laplaceKer1 z hs).continuousWithinAt) measurableSet_Ioi
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs x hx => ?_
    have hxpos : 0 < x := ha.trans hx.1
    have hspos : 0 < s := hs
    rw [Real.norm_eq_abs]
    unfold laplaceKer1
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (laplaceKer_nonneg x hspos)]
    have hker : laplaceKer x s ≤ laplaceKer a s := by
      unfold laplaceKer
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hspos.le _)
      apply Real.exp_le_exp.mpr
      have : a ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ ha.le hx.1.le 3
      gcongr
    have hfac : x ^ 2 / (3 * s) ≤ (b ^ 2 / 3) * s ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]
      have hx2 : x ^ 2 ≤ b ^ 2 := by nlinarith [hx.1, hx.2, ha]
      rw [show (b ^ 2 / 3) * s⁻¹ = b ^ 2 / (3 * s) by ring]
      gcongr
    calc x ^ 2 / (3 * s) * laplaceKer x s
        ≤ ((b ^ 2 / 3) * s ^ (-(1 : ℝ))) * laplaceKer a s :=
          mul_le_mul hfac hker (laplaceKer_nonneg x hspos) (by positivity)
      _ = bound s := by simp [bound]; ring
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs x _ => ?_
    unfold laplaceKer1 laplaceKer
    have hd : HasDerivAt (fun t : ℝ => -s - t ^ 3 / (9 * s)) (-(x ^ 2 / (3 * s))) x := by
      apply (((hasDerivAt_pow 3 x).div_const (9 * s)).const_sub (-s)).congr_deriv
      ring
    apply ((hd.exp).mul_const (s ^ (-(2 / 3 : ℝ)))).congr_deriv
    ring

theorem aiLaplace_deriv2 {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x => ∫ s in Ioi (0 : ℝ), laplaceKer1 x s)
      (∫ s in Ioi (0 : ℝ), laplaceKer2 z s) z := by
  let a := z / 2
  let b := z + 1
  have ha : 0 < a := by positivity
  have hmem : Ioo a b ∈ 𝓝 z := Ioo_mem_nhds (by change z / 2 < z; linarith) (by change z < z + 1; linarith)
  let bound : ℝ → ℝ := fun s =>
    (2 * b / 3) * (s ^ (-(1 : ℝ)) * laplaceKer a s) +
    (b ^ 4 / 9) * (s ^ (-(2 : ℝ)) * laplaceKer a s)
  have hb_int : IntegrableOn bound (Ioi 0) := by
    have h1 := (integrableOn_inv_pow_mul_laplaceKer ha 1).const_mul (2 * b / 3)
    have h2 := (integrableOn_inv_pow_mul_laplaceKer ha 2).const_mul (b ^ 4 / 9)
    exact IntegrableOn.congr_fun (h1.add h2) (fun s _ => by simp [bound]) measurableSet_Ioi
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := laplaceKer1)
    (F' := laplaceKer2) hmem ?_ ?_ ?_ ?_ hb_int ?_).2
  · exact Eventually.of_forall fun x => ContinuousOn.aestronglyMeasurable
      (fun s hs => (continuousAt_laplaceKer1 x hs).continuousWithinAt) measurableSet_Ioi
  · have h1 := (integrableOn_inv_pow_mul_laplaceKer hz 1).const_mul (-(z ^ 2 / 3))
    exact IntegrableOn.congr_fun h1 (fun s _ => by unfold laplaceKer1; simp [Real.rpow_neg_one]; ring)
      measurableSet_Ioi
  · exact ContinuousOn.aestronglyMeasurable
      (fun s hs => (continuousAt_laplaceKer2 z hs).continuousWithinAt) measurableSet_Ioi
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs x hx => ?_
    have hxpos : 0 < x := ha.trans hx.1
    have hspos : 0 < s := hs
    rw [Real.norm_eq_abs]
    unfold laplaceKer2
    rw [abs_mul, abs_of_nonneg (laplaceKer_nonneg x hspos)]
    have hker : laplaceKer x s ≤ laplaceKer a s := by
      unfold laplaceKer
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hspos.le _)
      apply Real.exp_le_exp.mpr
      have : a ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ ha.le hx.1.le 3
      gcongr
    have hfac : |-(2 * x / (3 * s)) + x ^ 4 / (9 * s ^ 2)| ≤
        (2 * b / 3) * s ^ (-(1 : ℝ)) + (b ^ 4 / 9) * s ^ (-(2 : ℝ)) := by
      calc |-(2 * x / (3 * s)) + x ^ 4 / (9 * s ^ 2)|
          ≤ |-(2 * x / (3 * s))| + |x ^ 4 / (9 * s ^ 2)| := abs_add_le _ _
        _ = 2 * x / (3 * s) + x ^ 4 / (9 * s ^ 2) := by
            rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ 2 * b / (3 * s) + b ^ 4 / (9 * s ^ 2) := by
            have hx1 : x ≤ b := hx.2.le
            have hx0 : 0 ≤ x := hxpos.le
            gcongr
        _ = (2 * b / 3) * s ^ (-(1 : ℝ)) + (b ^ 4 / 9) * s ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg_one, Real.rpow_neg hspos.le, Real.rpow_two]; ring
    calc |-(2 * x / (3 * s)) + x ^ 4 / (9 * s ^ 2)| * laplaceKer x s
        ≤ ((2 * b / 3) * s ^ (-(1 : ℝ)) + (b ^ 4 / 9) * s ^ (-(2 : ℝ))) * laplaceKer a s :=
          mul_le_mul hfac hker (laplaceKer_nonneg x hspos) (by positivity)
      _ = bound s := by simp [bound]; ring
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs x _ => ?_
    unfold laplaceKer2 laplaceKer1 laplaceKer
    have hd1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / (3 * s))) (-(2 * x / (3 * s))) x := by
      apply (((hasDerivAt_pow 2 x).div_const (3 * s)).neg).congr_deriv; ring
    have hd2 : HasDerivAt (fun t : ℝ => Real.exp (-s - t ^ 3 / (9 * s)) * s ^ (-(2 / 3 : ℝ)))
        (-(x ^ 2 / (3 * s)) * (Real.exp (-s - x ^ 3 / (9 * s)) * s ^ (-(2 / 3 : ℝ)))) x := by
      have hd : HasDerivAt (fun t : ℝ => -s - t ^ 3 / (9 * s)) (-(x ^ 2 / (3 * s))) x := by
        apply (((hasDerivAt_pow 3 x).div_const (9 * s)).const_sub (-s)).congr_deriv; ring
      apply ((hd.exp).mul_const (s ^ (-(2 / 3 : ℝ)))).congr_deriv; ring
    apply (hd1.mul hd2).congr_deriv
    ring

theorem aiLaplace_ode {z : ℝ} (hz : 0 < z) :
    (∫ s in Ioi (0 : ℝ), laplaceKer2 z s) = z * ∫ s in Ioi (0 : ℝ), laplaceKer z s := by
  have hint2 : IntegrableOn (laplaceKer2 z) (Ioi 0) := by
    have h1 := (integrableOn_inv_pow_mul_laplaceKer hz 1).const_mul (-(2 * z / 3))
    have h2 := (integrableOn_inv_pow_mul_laplaceKer hz 2).const_mul (z ^ 4 / 9)
    exact IntegrableOn.congr_fun (h1.add h2) (fun s hs => by
      have hs0 : 0 ≤ s := le_of_lt hs
      simp only [Pi.add_apply, Nat.cast_one, Real.rpow_neg_one, Nat.cast_ofNat,
        Real.rpow_neg hs0, Real.rpow_two, laplaceKer2]; ring) measurableSet_Ioi
  have hint0 : IntegrableOn (laplaceKer z) (Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_inv_pow_mul_laplaceKer hz 0)
      (fun s _ => by simp) measurableSet_Ioi
  have hdiff_eq : ∀ s > 0, HasDerivAt (laplaceKer z)
      ((-1 + z ^ 3 / (9 * s ^ 2) - 2 / (3 * s)) * laplaceKer z s) s := by
    intro s hs
    unfold laplaceKer
    have h1 : HasDerivAt (fun t : ℝ => -t - z ^ 3 / (9 * t)) (-1 + z ^ 3 / (9 * s ^ 2)) s := by
      have ha : HasDerivAt (fun t : ℝ => -t) (-1) s := (hasDerivAt_id' s).neg
      have hb : HasDerivAt (fun t : ℝ => z ^ 3 / (9 * t)) (-(z ^ 3 / (9 * s ^ 2))) s := by
        have hc : HasDerivAt (fun t : ℝ => 9 * t) 9 s := by
          simpa using (hasDerivAt_id' s).const_mul (9 : ℝ)
        apply (hc.inv (by positivity) |>.const_mul (z ^ 3)).congr_deriv
        field_simp [hs.ne']
      apply (ha.sub hb).congr_deriv; ring
    have h2 : HasDerivAt (fun t : ℝ => t ^ (-(2 / 3 : ℝ))) (-(2 / 3) * s ^ (-(2 / 3 : ℝ) - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    apply (h1.exp.mul h2).congr_deriv
    have hsp : s ^ (-(2 / 3 : ℝ) - 1) = s ^ (-(2 / 3 : ℝ)) / s := by
      rw [Real.rpow_sub hs, Real.rpow_one]
    rw [hsp]; ring
  have hker_zero_bot : Tendsto (laplaceKer z) (𝓝[>] 0) (𝓝 0) := by
    have hc : 0 < z ^ 3 / 9 := by positivity
    have hle : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ laplaceKer z s ∧
        laplaceKer z s ≤ (z ^ 3 / 9)⁻¹ * s ^ (1 / 3 : ℝ) := by
      intro s hs
      refine ⟨laplaceKer_nonneg z hs, ?_⟩
      unfold laplaceKer
      have h1 : Real.exp (-s - z ^ 3 / (9 * s)) ≤ Real.exp (-(z ^ 3 / (9 * s))) := by
        apply Real.exp_le_exp.mpr
        linarith [show z ^ 3 / (9 * s) = z ^ 3 / (9 * s) from rfl, hs.le]
      have h2 : z ^ 3 / (9 * s) ≤ Real.exp (z ^ 3 / (9 * s)) :=
        le_trans (by linarith) (Real.add_one_le_exp _)
      have h3 : Real.exp (-(z ^ 3 / (9 * s))) ≤ (z ^ 3 / (9 * s))⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (div_pos (pow_pos hz 3) (mul_pos (by norm_num) hs)) h2
      have h4 : (z ^ 3 / (9 * s))⁻¹ * s ^ (-(2 / 3 : ℝ)) = (z ^ 3 / 9)⁻¹ * s ^ (1 / 3 : ℝ) := by
        have hsp : s * s ^ (-(2 / 3 : ℝ)) = s ^ (1 / 3 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one s]
          rw [← Real.rpow_add hs]; norm_num
        calc (z ^ 3 / (9 * s))⁻¹ * s ^ (-(2 / 3 : ℝ))
            = ((z ^ 3 / 9)⁻¹ * s) * s ^ (-(2 / 3 : ℝ)) := by congr 1; field_simp [hz.ne', hs.ne']
          _ = (z ^ 3 / 9)⁻¹ * (s * s ^ (-(2 / 3 : ℝ))) := by ring
          _ = (z ^ 3 / 9)⁻¹ * s ^ (1 / 3 : ℝ) := by rw [hsp]
      calc Real.exp (-s - z ^ 3 / (9 * s)) * s ^ (-(2 / 3 : ℝ))
          ≤ Real.exp (-(z ^ 3 / (9 * s))) * s ^ (-(2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs.le _)
        _ ≤ (z ^ 3 / (9 * s))⁻¹ * s ^ (-(2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hs.le _)
        _ = (z ^ 3 / 9)⁻¹ * s ^ (1 / 3 : ℝ) := h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (eventually_of_mem self_mem_nhdsWithin fun s hs => (hle s hs).1)
      (eventually_of_mem self_mem_nhdsWithin fun s hs => (hle s hs).2)
    have h0 : Tendsto (fun s : ℝ => s ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc0 := Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)
      simpa using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmul := h0.const_mul (z ^ 3 / 9)⁻¹
    rw [mul_zero] at hmul
    exact hmul.congr fun s => by field_simp [hz.ne']
  have hker_zero_top : Tendsto (laplaceKer z) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
      ((eventually_ge_atTop (1 : ℝ)).mono fun s hs => laplaceKer_nonneg z (zero_lt_one.trans_le hs))
      ((eventually_ge_atTop (1 : ℝ)).mono fun s hs => ?_)
    unfold laplaceKer
    have h1 : Real.exp (-s - z ^ 3 / (9 * s)) ≤ Real.exp (-s) := by
      apply Real.exp_le_exp.mpr
      linarith [show 0 ≤ z ^ 3 / (9 * s) by positivity]
    have h2 : s ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num)
    simp only [Function.comp_apply]
    calc Real.exp (-s - z ^ 3 / (9 * s)) * s ^ (-(2 / 3 : ℝ))
        ≤ Real.exp (-s) * 1 := mul_le_mul h1 h2 (Real.rpow_nonneg (zero_le_one.trans hs) _) (Real.exp_pos _).le
      _ = Real.exp (-s) := mul_one _
  have hsub_zero : ∫ s in Ioi (0 : ℝ), (laplaceKer2 z s - z * laplaceKer z s) = 0 := by
    let fext : ℝ → ℝ := fun s => if 0 < s then laplaceKer z s else 0
    have hfext_cont : ContinuousWithinAt fext (Ici 0) 0 := by
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδb⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hker_zero_bot) ε hε
      refine ⟨δ, hδ, fun s hs hdist => ?_⟩
      simp only [fext, lt_irrefl, ↓reduceIte]
      rcases (mem_Ici.mp hs).eq_or_lt with rfl | hpos
      · simp [hε]
      · simp only [hpos, ↓reduceIte]
        exact hδb hpos hdist
    have hfext_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt fext
        ((-1 + z ^ 3 / (9 * x ^ 2) - 2 / (3 * x)) * laplaceKer z x) x := by
      intro x hx
      exact (hdiff_eq x hx).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hx) fun t ht => ite_eq_left ht)
    have hfext_top : Tendsto fext atTop (𝓝 0) :=
      hker_zero_top.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => (ite_eq_left ht).symm)
    have hf'_int : IntegrableOn
        (fun s => (-1 + z ^ 3 / (9 * s ^ 2) - 2 / (3 * s)) * laplaceKer z s) (Ioi 0) := by
      have h1 := integrableOn_inv_pow_mul_laplaceKer hz 0
      have h2 := integrableOn_inv_pow_mul_laplaceKer hz 2
      have h3 := integrableOn_inv_pow_mul_laplaceKer hz 1
      refine IntegrableOn.congr_fun
        ((h1.neg.add (h2.const_mul (z ^ 3 / 9))).sub (h3.const_mul (2 / 3))) ?_ measurableSet_Ioi
      intro s hs
      have hs0 : 0 ≤ s := le_of_lt hs
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Nat.cast_zero, neg_zero,
        Real.rpow_zero, one_mul, Nat.cast_one, Real.rpow_neg_one, Nat.cast_ofNat,
        Real.rpow_neg hs0, Real.rpow_two]
      ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hfext_cont hfext_deriv hf'_int hfext_top
    simp only [fext, lt_irrefl, ↓reduceIte, sub_self] at hftc
    have hcongr : (fun s => laplaceKer2 z s - z * laplaceKer z s) =
        fun s => z * ((-1 + z ^ 3 / (9 * s ^ 2) - 2 / (3 * s)) * laplaceKer z s) := by
      ext s; unfold laplaceKer2; ring
    rw [hcongr, integral_const_mul, hftc, mul_zero]
  rw [integral_sub hint2 (hint0.const_mul z), integral_const_mul] at hsub_zero
  linarith

theorem aiLaplace_eq_ai {z : ℝ} (hz : 0 < z) : aiLaplace z = ai z := by
  let c : ℝ := (3 : ℝ) ^ (-(1 / 6 : ℝ)) / (2 * Real.pi)
  let g : ℝ → ℝ := fun x => c * ∫ s in Ioi (0 : ℝ), laplaceKer x s
  let g' : ℝ → ℝ := fun x => c * ∫ s in Ioi (0 : ℝ), laplaceKer1 x s
  have hg1 : ∀ x > 0, HasDerivAt g (g' x) x := fun x hx => (aiLaplace_deriv1 hx).const_mul c
  have hg2 : ∀ x > 0, HasDerivAt g' (x * g x) x := by
    intro x hx
    apply ((aiLaplace_deriv2 hx).const_mul c).congr_deriv
    rw [aiLaplace_ode hx]
    simp only [g]; ring
  obtain ⟨basis⟩ := basis_exists
  have hw1 : ∀ x > 0, g x * deriv ai x - g' x * ai x = g 1 * deriv ai 1 - g' 1 * ai 1 := by
    intro x hx
    have h0 : ∀ t > 0, HasDerivAt (fun t => g t * deriv ai t - g' t * ai t) 0 t := by
      intro t ht
      apply (((hg1 t ht).mul (ai_equation.second t)).sub
        ((hg2 t ht).mul (ai_equation.first t))).congr_deriv
      ring
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (h0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (h0 t ht).deriv) hx zero_lt_one
  have hw2 : ∀ x > 0, g x * basis.secondRate x - g' x * basis.second x =
      g 1 * basis.secondRate 1 - g' 1 * basis.second 1 := by
    intro x hx
    have h0 : ∀ t > 0, HasDerivAt (fun t => g t * basis.secondRate t - g' t * basis.second t) 0 t := by
      intro t ht
      apply (((hg1 t ht).mul (basis.eqSecond.second t)).sub
        ((hg2 t ht).mul (basis.eqSecond.first t))).congr_deriv
      ring
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (h0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (h0 t ht).deriv) hx zero_lt_one
  have hw0 : ∀ x : ℝ, ai x * basis.secondRate x - deriv ai x * basis.second x =
      ai 1 * basis.secondRate 1 - deriv ai 1 * basis.second 1 :=
    fun x => ai_equation.wronskian basis.eqSecond x 1
  let W0 : ℝ := ai 1 * basis.secondRate 1 - deriv ai 1 * basis.second 1
  have hW0_ne : W0 ≠ 0 := by
    have h := ai_equation.wronskian basis.eqSecond 1 0
    rw [ai_zero, basis.secondAt, basis.secondRateAt] at h
    simp only [W0, h, mul_one, mul_zero, sub_zero]
    exact initial_positive.ne'
  let C1 : ℝ := (g 1 * basis.secondRate 1 - g' 1 * basis.second 1) / W0
  let C2 : ℝ := (ai 1 * g' 1 - deriv ai 1 * g 1) / W0
  have hcomb : ∀ x > 0, g x = C1 * ai x + C2 * basis.second x := by
    intro x hx
    have e1 := hw1 x hx
    have e2 := hw2 x hx
    have e0 := hw0 x
    simp only [C1, C2]
    field_simp [hW0_ne]
    linear_combination ai x * e2 - basis.second x * e1 - g x * e0
  have hg_tendsto_top : Tendsto g atTop (𝓝 0) := by
    have hint_half : IntegrableOn (fun s : ℝ => Real.exp (-s / 2) * s ^ (-(2 / 3 : ℝ))) (Ioi 0) := by
      have := integrableOn_exp_rpow (1 / 2) (by norm_num) (-(2 / 3)) (by norm_num)
      refine this.congr_fun (fun s _ => by congr 2; ring) measurableSet_Ioi
    let K : ℝ := ∫ s in Ioi (0 : ℝ), Real.exp (-s / 2) * s ^ (-(2 / 3 : ℝ))
    have hbound : ∀ x > 0, 0 ≤ g x ∧ g x ≤ c * K * Real.exp (-(1 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) := by
      intro x hx
      refine ⟨mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun s hs => laplaceKer_nonneg x hs), ?_⟩
      have h1 : ∫ s in Ioi (0 : ℝ), laplaceKer x s ≤
          ∫ s in Ioi (0 : ℝ), Real.exp (-(1 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) *
            (Real.exp (-s / 2) * s ^ (-(2 / 3 : ℝ))) :=
        setIntegral_mono_on (by simpa using integrableOn_inv_pow_mul_laplaceKer hx 0)
          (hint_half.const_mul _) measurableSet_Ioi fun s hs => laplaceKer_le_exp_bound hx hs
      rw [integral_const_mul] at h1
      calc g x ≤ c * (Real.exp (-(1 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) * K) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c * K * Real.exp (-(1 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) := by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => (hbound x hx).1)
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => (hbound x hx).2)
    have hr : Tendsto (fun x : ℝ => -(1 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) atTop atBot := by
      have hp : Tendsto (fun x : ℝ => x ^ (3 / 2 : ℝ)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num)
      have hcomp := tendsto_neg_atTop_atBot.comp (hp.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3))
      exact hcomp.congr fun x => by simp [neg_mul]
    simpa using (Real.tendsto_exp_atBot.comp hr).const_mul (c * K)
  have hC2_zero : C2 = 0 := by
    have hlim : Tendsto (fun x => C2 * basis.second x) atTop (𝓝 0) := by
      have hsub := hg_tendsto_top.sub (ai_decay.const_mul C1)
      simp only [mul_zero, sub_zero] at hsub
      exact hsub.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => by linarith [hcomb x hx])
    have habs : |C2| ≤ 0 := by
      apply ge_of_tendsto (by simpa using hlim.abs : Tendsto (fun x => |C2 * basis.second x|) atTop (𝓝 0))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _)
        (hx.trans ((basis.second_lower x (zero_le_one.trans hx)).trans (le_abs_self _)))
    exact abs_nonpos_iff.mp habs
  have hC1_eq : ∀ x > 0, g x = C1 * ai x := by
    intro x hx; simpa [hC2_zero] using hcomb x hx
  have hg_tendsto_zero : Tendsto g (𝓝[>] 0) (𝓝 initialAi) := by
    have hdom : IntegrableOn (fun s : ℝ => Real.exp (-s) * s ^ (-(2 / 3 : ℝ))) (Ioi 0) :=
      IntegrableOn.congr_fun (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 3))
        (fun s _ => by congr 2; norm_num) measurableSet_Ioi
    have hInt : Tendsto (fun x : ℝ => ∫ s in Ioi (0 : ℝ), laplaceKer x s) (𝓝[>] 0)
        (𝓝 (∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (-(2 / 3 : ℝ)))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun s => Real.exp (-s) * s ^ (-(2 / 3 : ℝ))) ?_ ?_ hdom ?_
      · exact Eventually.of_forall fun x => ContinuousOn.aestronglyMeasurable
          (fun s hs => (continuousAt_laplaceKer x hs).continuousWithinAt) measurableSet_Ioi
      · exact eventually_of_mem self_mem_nhdsWithin fun x hx =>
          (ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
            have hspos : 0 < s := hs
            have hxpos : 0 < x := hx
            rw [Real.norm_eq_abs, abs_of_nonneg (laplaceKer_nonneg x hspos)]
            unfold laplaceKer
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hspos.le _)
            apply Real.exp_le_exp.mpr
            linarith [show 0 ≤ x ^ 3 / (9 * s) by positivity]
      · exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
          unfold laplaceKer
          have h1 : Tendsto (fun x : ℝ => -s - x ^ 3 / (9 * s)) (𝓝[>] 0) (𝓝 (-s)) := by
            have hc : Continuous (fun x : ℝ => -s - x ^ 3 / (9 * s)) := by fun_prop
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          exact (Real.continuous_exp.continuousAt.tendsto.comp h1).mul_const _
    have hgamma : ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (-(2 / 3 : ℝ)) = Real.Gamma (1 / 3) := by
      have h := Real.Gamma_eq_integral (s := (1 / 3 : ℝ)) (by norm_num)
      rw [h]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      congr 2; norm_num
    have hval : c * Real.Gamma (1 / 3) = initialAi := by
      have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
      have hsin : Real.sin (Real.pi * (1 / 3 : ℝ)) = Real.sqrt 3 / 2 := by
        rw [mul_one_div, Real.sin_pi_div_three]
      rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, hsin] at hrefl
      have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      have h3p : (0 : ℝ) < 3 := by norm_num
      have hG1 : Real.Gamma (1 / 3) = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (2 / 3)) := by
        have hsr3 : Real.sqrt 3 ≠ 0 := by positivity
        field_simp [hG2, hsr3] at hrefl ⊢
        linarith
      simp only [c, initialAi, hG1]
      have h3pow : (3 : ℝ) ^ (-(1 / 6 : ℝ)) / Real.sqrt 3 = 1 / (3 : ℝ) ^ (2 / 3 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub h3p,
          show -(1 / 6 : ℝ) - 1 / 2 = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg h3p.le, one_div]
      calc (3 : ℝ) ^ (-(1 / 6 : ℝ)) / (2 * Real.pi) * (2 * Real.pi / (Real.sqrt 3 * Real.Gamma (2 / 3)))
          = ((3 : ℝ) ^ (-(1 / 6 : ℝ)) / Real.sqrt 3) / Real.Gamma (2 / 3) := by
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
            have hsr3 : Real.sqrt 3 ≠ 0 := by positivity
            field_simp [hpi, hsr3, hG2]
        _ = 1 / ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)) := by rw [h3pow]; ring
    rw [hgamma] at hInt
    have hmul := hInt.const_mul c
    rwa [hval] at hmul
  have hC1_one : C1 = 1 := by
    have hRHS : Tendsto (fun x => C1 * ai x) (𝓝[>] 0) (𝓝 (C1 * initialAi)) := by
      simpa [ai_zero] using ((ai_equation.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul C1
    have hLHS : Tendsto (fun x => C1 * ai x) (𝓝[>] 0) (𝓝 initialAi) :=
      hg_tendsto_zero.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx => hC1_eq x hx)
    have heq := tendsto_nhds_unique hLHS hRHS
    have hi := initial_positive.ne'
    have hmul : C1 * initialAi = 1 * initialAi := by linarith
    exact mul_right_cancel₀ hi hmul
  change g z = ai z
  rw [hC1_eq z hz, hC1_one, one_mul]

/-! ### Exact DLMF 9.7.5 leading asymptotic via Laplace's method -/

/-- Exact normalized Airy prefactor `2 √π z^(1/4) exp((2/3) z^(3/2)) Ai(z)`. -/
def aiPrefactor (z : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * z ^ (1 / 4 : ℝ) * Real.exp ((2 / 3 : ℝ) * z ^ (3 / 2 : ℝ)) * ai z

theorem aiPrefactor_pos {z : ℝ} (hz : 0 < z) : 0 < aiPrefactor z := by
  unfold aiPrefactor
  have := ai_pos_of_nonneg hz.le
  positivity

/-- The explicit smooth bijection `w ↦ w + √(1 + w^2)` mapping `ℝ` onto `(0, ∞)`. -/
def posShift (w : ℝ) : ℝ := w + Real.sqrt (1 + w ^ 2)

theorem posShift_pos (w : ℝ) : 0 < posShift w := by
  unfold posShift
  have h : |w| < Real.sqrt (1 + w ^ 2) := by
    calc |w| = Real.sqrt (w ^ 2) := (Real.sqrt_sq_eq_abs w).symm
      _ < Real.sqrt (1 + w ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith)
  linarith [neg_abs_le w]

theorem posShift_inv (w : ℝ) : (posShift w)⁻¹ = Real.sqrt (1 + w ^ 2) - w := by
  have hp := posShift_pos w
  have hprod : posShift w * (Real.sqrt (1 + w ^ 2) - w) = 1 := by
    unfold posShift
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + w ^ 2 by positivity)]
  exact (eq_inv_of_mul_eq_one_right hprod).symm

theorem posShift_add_inv (w : ℝ) : posShift w + (posShift w)⁻¹ = 2 * Real.sqrt (1 + w ^ 2) := by
  rw [posShift_inv]; unfold posShift; ring

theorem posShift_sub_inv (w : ℝ) : posShift w - (posShift w)⁻¹ = 2 * w := by
  rw [posShift_inv]; unfold posShift; ring

theorem posShift_sq_add_inv_sq (w : ℝ) :
    posShift w ^ 2 + (posShift w ^ 2)⁻¹ = 2 + 4 * w ^ 2 := by
  have h := posShift_sub_inv w
  have hp := (posShift_pos w).ne'
  have hsq : (posShift w - (posShift w)⁻¹) ^ 2 = posShift w ^ 2 + (posShift w ^ 2)⁻¹ - 2 := by
    field_simp [hp]; ring
  nlinarith [h, hsq, show (posShift w - (posShift w)⁻¹) ^ 2 = (2 * w) ^ 2 by rw [h]]

theorem hasDerivAt_posShift (w : ℝ) :
    HasDerivAt posShift (posShift w / Real.sqrt (1 + w ^ 2)) w := by
  unfold posShift
  have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * w) w := by
    apply ((hasDerivAt_pow 2 w).const_add 1).congr_deriv; ring
  have h2 := Real.hasDerivAt_sqrt (show 1 + w ^ 2 ≠ 0 by positivity) |>.comp w h1
  apply ((hasDerivAt_id w).add h2).congr_deriv
  have hsr : 0 < Real.sqrt (1 + w ^ 2) := by positivity
  field_simp [hsr.ne']
  ring

theorem posShift_strictMono : StrictMono posShift :=
  strictMono_of_deriv_pos fun w => by
    rw [(hasDerivAt_posShift w).deriv]
    exact div_pos (posShift_pos w) (by positivity)

theorem posShift_image_univ : posShift '' univ = Ioi (0 : ℝ) := by
  ext y
  constructor
  · rintro ⟨w, _, rfl⟩; exact posShift_pos w
  · intro hy
    refine ⟨(y - y⁻¹) / 2, trivial, ?_⟩
    unfold posShift
    have hsq : 1 + ((y - y⁻¹) / 2) ^ 2 = ((y + y⁻¹) / 2) ^ 2 := by
      field_simp [hy.ne']; ring
    have hyn : 0 < y := hy
    have hpos : 0 ≤ (y + y⁻¹) / 2 := by positivity
    rw [hsq, Real.sqrt_sq hpos]
    ring

theorem aiPrefactor_integral {z : ℝ} (hz : 0 < z) :
    aiPrefactor z = (Real.sqrt Real.pi)⁻¹ *
      ∫ u : ℝ, Real.exp (-(u ^ 2)) *
        ((posShift (u / (2 * Real.sqrt (z ^ (3 / 2 : ℝ) / 3)))) ^ (2 / 3 : ℝ) /
          Real.sqrt (1 + (u / (2 * Real.sqrt (z ^ (3 / 2 : ℝ) / 3))) ^ 2)) := by
  let a : ℝ := z ^ (3 / 2 : ℝ) / 3
  have ha : 0 < a := by positivity
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos_of_pos ha
  let φ : ℝ → ℝ := fun u => a * posShift (u / (2 * Real.sqrt a)) ^ 2
  have hφ_pos : ∀ u, 0 < φ u := fun u => by simp [φ]; exact mul_pos ha (pow_pos (posShift_pos _) 2)
  have hφ_deriv : ∀ u, HasDerivAt φ
      (φ u / (Real.sqrt a * Real.sqrt (1 + (u / (2 * Real.sqrt a)) ^ 2))) u := by
    intro u
    let w := u / (2 * Real.sqrt a)
    have hps := (hasDerivAt_posShift w).comp u ((hasDerivAt_id u).div_const (2 * Real.sqrt a))
    have hsq := (hps.pow 2).const_mul a
    apply hsq.congr_deriv
    have hsr : 0 < Real.sqrt (1 + w ^ 2) := by positivity
    have hsa_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    simp only [φ, Function.comp_apply, id_eq, Nat.add_one_sub_one, pow_one]
    change a * (2 * posShift w * (posShift w / Real.sqrt (1 + w ^ 2) * (1 / (2 * Real.sqrt a)))) =
      a * posShift w ^ 2 / (Real.sqrt a * Real.sqrt (1 + w ^ 2))
    field_simp [hsqa.ne', hsr.ne']
  have hφ_mono : StrictMono φ := by
    intro u v huv
    simp only [φ]
    have h1 : posShift (u / (2 * Real.sqrt a)) < posShift (v / (2 * Real.sqrt a)) :=
      posShift_strictMono (div_lt_div_of_pos_right huv (by positivity))
    have hp := posShift_pos (u / (2 * Real.sqrt a))
    gcongr
  have himg : φ '' univ = Ioi (0 : ℝ) := by
    ext s
    constructor
    · rintro ⟨u, _, rfl⟩; exact hφ_pos u
    · intro hs
      have hsr : 0 < Real.sqrt (s / a) := Real.sqrt_pos_of_pos (div_pos hs ha)
      have hmem : Real.sqrt (s / a) ∈ posShift '' univ := by
        rw [posShift_image_univ]; exact hsr
      obtain ⟨w, _, hw⟩ := hmem
      refine ⟨2 * Real.sqrt a * w, trivial, ?_⟩
      simp only [φ]
      rw [mul_div_cancel_left₀ _ (by positivity : 2 * Real.sqrt a ≠ 0), hw,
        Real.sq_sqrt (div_pos hs ha).le, mul_div_cancel₀ _ ha.ne']
  have hcov : ∫ s in Ioi (0 : ℝ), laplaceKer z s =
      ∫ u : ℝ, (φ u / (Real.sqrt a * Real.sqrt (1 + (u / (2 * Real.sqrt a)) ^ 2))) *
        laplaceKer z (φ u) := by
    rw [← himg]
    have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun u _ => (hφ_deriv u).hasDerivWithinAt) hφ_mono.injective.injOn (laplaceKer z)
    rw [setIntegral_univ] at h
    rw [h]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [smul_eq_mul, abs_of_pos (div_pos (hφ_pos u) (by positivity))]
  have hker_eq : ∀ u : ℝ,
      Real.exp (2 * a) * ((φ u / (Real.sqrt a * Real.sqrt (1 + (u / (2 * Real.sqrt a)) ^ 2))) *
        laplaceKer z (φ u)) =
      a ^ (-(1 / 6 : ℝ)) * (Real.exp (-(u ^ 2)) *
        ((posShift (u / (2 * Real.sqrt a))) ^ (2 / 3 : ℝ) /
          Real.sqrt (1 + (u / (2 * Real.sqrt a)) ^ 2))) := by
    intro u
    let w := u / (2 * Real.sqrt a)
    have haz : z ^ 3 / 9 = a ^ 2 := by
      simp only [a, div_pow]
      have : (z ^ (3 / 2 : ℝ)) ^ 2 = z ^ 3 := by
        rw [← Real.rpow_mul_natCast hz.le]; norm_num
      rw [this]; norm_num
    have harg : 2 * a + (-φ u - z ^ 3 / (9 * φ u)) = -(u ^ 2) := by
      have hdiv : z ^ 3 / (9 * φ u) = a * (posShift w ^ 2)⁻¹ := by
        rw [show z ^ 3 / (9 * φ u) = (z ^ 3 / 9) / φ u by ring, haz]
        change a ^ 2 / (a * posShift w ^ 2) = a * (posShift w ^ 2)⁻¹
        field_simp [ha.ne', (posShift_pos w).ne']
      rw [hdiv]
      change 2 * a + (-(a * posShift w ^ 2) - a * (posShift w ^ 2)⁻¹) = -(u ^ 2)
      have hsum := posShift_sq_add_inv_sq w
      have hwu : 4 * a * w ^ 2 = u ^ 2 := by
        simp only [w, div_pow, mul_pow]
        have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
        rw [hsa]
        field_simp [ha.ne']
        ring
      nlinarith [hsum, hwu]
    have hpow : φ u * (φ u) ^ (-(2 / 3 : ℝ)) = a ^ (1 / 3 : ℝ) * (posShift w) ^ (2 / 3 : ℝ) := by
      have h1 : φ u * (φ u) ^ (-(2 / 3 : ℝ)) = (φ u) ^ (1 / 3 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (φ u)]
        rw [← Real.rpow_add (hφ_pos u)]; norm_num
      rw [h1]
      change (a * posShift w ^ 2) ^ (1 / 3 : ℝ) = _
      rw [Real.mul_rpow ha.le (sq_nonneg _), ← Real.rpow_natCast (posShift w) 2,
        ← Real.rpow_mul (posShift_pos w).le]
      norm_num
    have ha_pow : a ^ (1 / 3 : ℝ) / Real.sqrt a = a ^ (-(1 / 6 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub ha]; norm_num
    unfold laplaceKer
    calc Real.exp (2 * a) * ((φ u / (Real.sqrt a * Real.sqrt (1 + w ^ 2))) *
            (Real.exp (-φ u - z ^ 3 / (9 * φ u)) * (φ u) ^ (-(2 / 3 : ℝ))))
        = (Real.exp (2 * a) * Real.exp (-φ u - z ^ 3 / (9 * φ u))) *
            ((φ u * (φ u) ^ (-(2 / 3 : ℝ))) / (Real.sqrt a * Real.sqrt (1 + w ^ 2))) := by
              ring
      _ = Real.exp (-(u ^ 2)) *
            ((a ^ (1 / 3 : ℝ) * (posShift w) ^ (2 / 3 : ℝ)) / (Real.sqrt a * Real.sqrt (1 + w ^ 2))) := by
              rw [← Real.exp_add, harg, hpow]
      _ = (a ^ (1 / 3 : ℝ) / Real.sqrt a) * (Real.exp (-(u ^ 2)) *
            ((posShift w) ^ (2 / 3 : ℝ) / Real.sqrt (1 + w ^ 2))) := by
              ring
      _ = a ^ (-(1 / 6 : ℝ)) * (Real.exp (-(u ^ 2)) *
            ((posShift w) ^ (2 / 3 : ℝ) / Real.sqrt (1 + w ^ 2))) := by
              rw [ha_pow]
  have hpref : 2 * Real.sqrt Real.pi * z ^ (1 / 4 : ℝ) * ((3 : ℝ) ^ (-(1 / 6 : ℝ)) / (2 * Real.pi)) *
      a ^ (-(1 / 6 : ℝ)) = (Real.sqrt Real.pi)⁻¹ := by
    have h3p : (0 : ℝ) < 3 := by norm_num
    have ha_eq : a ^ (-(1 / 6 : ℝ)) = z ^ (-(1 / 4 : ℝ)) * (3 : ℝ) ^ (1 / 6 : ℝ) := by
      simp only [a]
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hz.le,
        div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
      norm_num
    rw [ha_eq]
    have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    have hz1 : z ^ (1 / 4 : ℝ) * z ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hz]; norm_num
    have h31 : (3 : ℝ) ^ (-(1 / 6 : ℝ)) * (3 : ℝ) ^ (1 / 6 : ℝ) = 1 := by
      rw [← Real.rpow_add h3p]; norm_num
    have hsπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos_of_pos Real.pi_pos).ne'
    have hdivπ : Real.sqrt Real.pi / Real.pi = (Real.sqrt Real.pi)⁻¹ := by
      conv_lhs => rhs; rw [← hpi]
      field_simp [hsπ]
    calc 2 * Real.sqrt Real.pi * z ^ (1 / 4 : ℝ) * ((3 : ℝ) ^ (-(1 / 6 : ℝ)) / (2 * Real.pi)) *
            (z ^ (-(1 / 4 : ℝ)) * (3 : ℝ) ^ (1 / 6 : ℝ))
        = (Real.sqrt Real.pi / Real.pi) * (z ^ (1 / 4 : ℝ) * z ^ (-(1 / 4 : ℝ))) *
            ((3 : ℝ) ^ (-(1 / 6 : ℝ)) * (3 : ℝ) ^ (1 / 6 : ℝ)) := by ring
      _ = Real.sqrt Real.pi / Real.pi := by rw [hz1, h31, mul_one, mul_one]
      _ = (Real.sqrt Real.pi)⁻¹ := hdivπ
  have h2a : (2 / 3 : ℝ) * z ^ (3 / 2 : ℝ) = 2 * a := by simp [a]; ring
  rw [aiPrefactor, ← aiLaplace_eq_ai hz, aiLaplace, h2a, hcov]
  calc 2 * Real.sqrt Real.pi * z ^ (1 / 4 : ℝ) * Real.exp (2 * a) *
          (((3 : ℝ) ^ (-(1 / 6 : ℝ)) / (2 * Real.pi)) *
            ∫ u : ℝ, (φ u / (Real.sqrt a * Real.sqrt (1 + (u / (2 * Real.sqrt a)) ^ 2))) * laplaceKer z (φ u))
      = 2 * Real.sqrt Real.pi * z ^ (1 / 4 : ℝ) * ((3 : ℝ) ^ (-(1 / 6 : ℝ)) / (2 * Real.pi)) *
          (Real.exp (2 * a) * ∫ u : ℝ,
            (φ u / (Real.sqrt a * Real.sqrt (1 + (u / (2 * Real.sqrt a)) ^ 2))) * laplaceKer z (φ u)) := by ring
    _ = 2 * Real.sqrt Real.pi * z ^ (1 / 4 : ℝ) * ((3 : ℝ) ^ (-(1 / 6 : ℝ)) / (2 * Real.pi)) *
          ∫ u : ℝ, Real.exp (2 * a) *
            ((φ u / (Real.sqrt a * Real.sqrt (1 + (u / (2 * Real.sqrt a)) ^ 2))) * laplaceKer z (φ u)) := by
              rw [integral_const_mul]
    _ = 2 * Real.sqrt Real.pi * z ^ (1 / 4 : ℝ) * ((3 : ℝ) ^ (-(1 / 6 : ℝ)) / (2 * Real.pi)) *
          (a ^ (-(1 / 6 : ℝ)) * ∫ u : ℝ, Real.exp (-(u ^ 2)) *
            ((posShift (u / (2 * Real.sqrt a))) ^ (2 / 3 : ℝ) /
              Real.sqrt (1 + (u / (2 * Real.sqrt a)) ^ 2))) := by
              congr 1; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall hker_eq)
    _ = (Real.sqrt Real.pi)⁻¹ * _ := by rw [← hpref]; ring

theorem tendsto_aiPrefactor_atTop : Tendsto aiPrefactor atTop (𝓝 1) := by
  let g : ℝ → ℝ → ℝ := fun z u =>
    Real.exp (-(u ^ 2)) *
      ((posShift (u / (2 * Real.sqrt (z ^ (3 / 2 : ℝ) / 3)))) ^ (2 / 3 : ℝ) /
        Real.sqrt (1 + (u / (2 * Real.sqrt (z ^ (3 / 2 : ℝ) / 3))) ^ 2))
  have hgauss : Integrable (fun u : ℝ => (2 : ℝ) ^ (2 / 3 : ℝ) * Real.exp (-(u ^ 2))) := by
    simpa using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul ((2 : ℝ) ^ (2 / 3 : ℝ))
  have hlim : Tendsto (fun z : ℝ => ∫ u : ℝ, g z u) atTop (𝓝 (∫ u : ℝ, Real.exp (-(u ^ 2)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => (2 : ℝ) ^ (2 / 3 : ℝ) * Real.exp (-(u ^ 2))) ?_ ?_ hgauss ?_
    · exact Eventually.of_forall fun z => by
        refine Continuous.aestronglyMeasurable ?_
        have hps : Continuous posShift := by
          unfold posShift; fun_prop
        have hw : Continuous fun u : ℝ => u / (2 * Real.sqrt (z ^ (3 / 2 : ℝ) / 3)) :=
          continuous_id.div_const _
        have hnum : Continuous fun u : ℝ => (posShift (u / (2 * Real.sqrt (z ^ (3 / 2 : ℝ) / 3)))) ^ (2 / 3 : ℝ) :=
          (hps.comp hw).rpow_const (fun u => Or.inl (posShift_pos _).ne')
        have hden : Continuous fun u : ℝ => Real.sqrt (1 + (u / (2 * Real.sqrt (z ^ (3 / 2 : ℝ) / 3))) ^ 2) :=
          (continuous_const.add (hw.pow 2)).sqrt
        exact (Real.continuous_exp.comp (continuous_id.pow 2).neg).mul
          (hnum.div hden fun u => by positivity)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z _
      refine Eventually.of_forall fun u => ?_
      set w := u / (2 * Real.sqrt (z ^ (3 / 2 : ℝ) / 3))
      have hpos_g : 0 ≤ g z u := mul_nonneg (Real.exp_pos _).le
        (div_nonneg (Real.rpow_nonneg (posShift_pos w).le _) (Real.sqrt_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg hpos_g]
      have he : posShift w ≤ 2 * Real.sqrt (1 + w ^ 2) := by
        unfold posShift
        have : w ≤ Real.sqrt (1 + w ^ 2) := by
          calc w ≤ |w| := le_abs_self w
            _ = Real.sqrt (w ^ 2) := (Real.sqrt_sq_eq_abs w).symm
            _ ≤ Real.sqrt (1 + w ^ 2) := Real.sqrt_le_sqrt (by linarith)
        linarith
      have hpow : (posShift w) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * (1 + w ^ 2) ^ (1 / 3 : ℝ) := by
        calc (posShift w) ^ (2 / 3 : ℝ)
            ≤ (2 * Real.sqrt (1 + w ^ 2)) ^ (2 / 3 : ℝ) :=
              Real.rpow_le_rpow (posShift_pos w).le he (by norm_num)
          _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (Real.sqrt (1 + w ^ 2)) ^ (2 / 3 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (1 + w ^ 2) ^ (1 / 3 : ℝ) := by
              congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
      have hfrac : (posShift w) ^ (2 / 3 : ℝ) / Real.sqrt (1 + w ^ 2) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        refine hpow.trans ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg w]) (by norm_num)
      change Real.exp (-(u ^ 2)) * ((posShift w) ^ (2 / 3 : ℝ) / Real.sqrt (1 + w ^ 2)) ≤ _
      nlinarith [Real.exp_pos (-(u ^ 2)), hfrac]
    · refine Eventually.of_forall fun u => ?_
      have hden : Tendsto (fun z : ℝ => 2 * Real.sqrt (z ^ (3 / 2 : ℝ) / 3)) atTop atTop := by
        have h1 : Tendsto (fun z : ℝ => z ^ (3 / 2 : ℝ) / 3) atTop atTop :=
          (tendsto_rpow_atTop (by norm_num)).atTop_div_const (by norm_num)
        exact (Real.tendsto_sqrt_atTop.comp h1).const_mul_atTop (by norm_num)
      have hw : Tendsto (fun z : ℝ => u / (2 * Real.sqrt (z ^ (3 / 2 : ℝ) / 3))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      have hps0 : posShift 0 = 1 := by simp [posShift]
      have hps_cont : Continuous posShift := by unfold posShift; fun_prop
      have hnum : Tendsto (fun z : ℝ =>
          (posShift (u / (2 * Real.sqrt (z ^ (3 / 2 : ℝ) / 3)))) ^ (2 / 3 : ℝ)) atTop (𝓝 1) := by
        have := ((hps_cont.tendsto 0).comp hw).rpow_const (p := (2 / 3 : ℝ)) (Or.inl (by simp [hps0]))
        simpa [hps0] using this
      have hd : Tendsto (fun z : ℝ =>
          Real.sqrt (1 + (u / (2 * Real.sqrt (z ^ (3 / 2 : ℝ) / 3))) ^ 2)) atTop (𝓝 1) := by
        have := ((hw.pow 2).const_add 1).sqrt
        simpa using this
      simpa [g] using (hnum.div hd one_ne_zero).const_mul (Real.exp (-(u ^ 2)))
  have hval : ∫ u : ℝ, Real.exp (-(u ^ 2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  rw [hval] at hlim
  have hscaled := hlim.const_mul (Real.sqrt Real.pi)⁻¹
  rw [inv_mul_cancel₀ (by positivity)] at hscaled
  exact hscaled.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun z hz => (aiPrefactor_integral hz).symm)

/-- Quantitative DLMF 9.7.5 bound for ALL `z > 0`:
`-(5 / 48) * z^(-3/2) ≤ log (2 √π z^(1/4) exp((2/3) z^(3/2)) Ai(z)) ≤ 0`. -/
theorem log_aiPrefactor_bounds {z : ℝ} (hz : 0 < z) :
    -(5 / (48 * z ^ (3 / 2 : ℝ))) ≤ Real.log (aiPrefactor z) ∧ Real.log (aiPrefactor z) ≤ 0 := by
  have hderiv : ∀ x > 0, HasDerivAt (fun t => Real.log (aiPrefactor t)) (-rateRem x) x := by
    intro x hx
    have hpos_ai : ai x ≠ 0 := (ai_pos_of_nonneg hx.le).ne'
    have hsum : ∀ t > 0, Real.log (aiPrefactor t) =
        Real.log (2 * Real.sqrt Real.pi) + (1 / 4 : ℝ) * Real.log t +
          (2 / 3 : ℝ) * t ^ (3 / 2 : ℝ) + Real.log (ai t) := by
      intro t ht
      unfold aiPrefactor
      rw [Real.log_mul (by positivity) (ai_pos_of_nonneg ht.le).ne',
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos ht _).ne',
        Real.log_exp, Real.log_rpow ht]
    have hd_rhs : HasDerivAt (fun t =>
        Real.log (2 * Real.sqrt Real.pi) + (1 / 4 : ℝ) * Real.log t +
          (2 / 3 : ℝ) * t ^ (3 / 2 : ℝ) + Real.log (ai t)) (-rateRem x) x := by
      have d1 : HasDerivAt (fun _ : ℝ => Real.log (2 * Real.sqrt Real.pi)) 0 x := hasDerivAt_const _ _
      have d2 : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * Real.log t) (4 * x)⁻¹ x := by
        apply ((Real.hasDerivAt_log hx.ne').const_mul (1 / 4 : ℝ)).congr_deriv; ring
      have d3 : HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t ^ (3 / 2 : ℝ)) (Real.sqrt x) x := by
        apply ((Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hx.ne')).const_mul (2 / 3 : ℝ)).congr_deriv
        rw [Real.sqrt_eq_rpow]
        norm_num
        ring
      have d4 : HasDerivAt (fun t : ℝ => Real.log (ai t)) (-logRate x) x := by
        apply ((ai_equation.first x).log hpos_ai).congr_deriv
        unfold logRate; ring
      apply (((d1.add d2).add d3).add d4).congr_deriv
      unfold rateRem; ring
    exact hd_rhs.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hx) fun t ht => hsum t ht)
  have hmono : MonotoneOn (fun t => Real.log (aiPrefactor t)) (Ici z) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici z)
      (fun x hx => (hderiv x (lt_of_lt_of_le hz hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (lt_of_lt_of_le hz (interior_subset hx))).hasDerivWithinAt) ?_
    intro x hx
    linarith [(rateRem_bounds (lt_of_lt_of_le hz (interior_subset hx))).2]
  have htend : Tendsto (fun t => Real.log (aiPrefactor t)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_aiPrefactor_atTop
    rw [Real.log_one] at h
    exact h
  have hle_zero : Real.log (aiPrefactor z) ≤ 0 :=
    ge_of_tendsto htend ((eventually_ge_atTop z).mono fun x hx =>
      hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx)
  have hge_R : ∀ R ≥ z, Real.log (aiPrefactor R) - 5 / (48 * z ^ (3 / 2 : ℝ)) ≤
      Real.log (aiPrefactor z) := by
    intro R hR
    have hftc : ∫ t in z..R, (-rateRem t) = Real.log (aiPrefactor R) - Real.log (aiPrefactor z) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hderiv x (lt_of_lt_of_le hz (by rw [uIcc_of_le hR] at hx; exact hx.1)))
      refine ContinuousOn.intervalIntegrable_of_Icc hR ?_
      intro x hx
      exact (hasDerivAt_rateRem (lt_of_lt_of_le hz hx.1)).continuousAt.neg.continuousWithinAt
    have hbd : ∫ t in z..R, (-rateRem t) ≤ ∫ t in z..R, (5 / 32 : ℝ) * t ^ (-(5 / 2 : ℝ)) := by
      apply intervalIntegral.integral_mono_on hR
      · refine ContinuousOn.intervalIntegrable_of_Icc hR ?_
        intro x hx
        exact (hasDerivAt_rateRem (lt_of_lt_of_le hz hx.1)).continuousAt.neg.continuousWithinAt
      · refine ContinuousOn.intervalIntegrable_of_Icc hR ?_
        intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hz hx.1
        exact ((Real.continuousAt_rpow_const _ _ (Or.inl hxpos.ne')).const_mul _).continuousWithinAt
      · intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hz hx.1
        have h := (rateRem_bounds hxpos).1
        rw [Real.rpow_neg hxpos.le]
        linarith [show (5 / 32 : ℝ) * (x ^ (5 / 2 : ℝ))⁻¹ = 5 / (32 * x ^ (5 / 2 : ℝ)) by ring]
    have hval : ∫ t in z..R, (5 / 32 : ℝ) * t ^ (-(5 / 2 : ℝ)) ≤ 5 / (48 * z ^ (3 / 2 : ℝ)) := by
      let ant : ℝ → ℝ := fun t => -(5 / 48 : ℝ) * t ^ (-(3 / 2 : ℝ))
      have hant : ∀ x ∈ uIcc z R, HasDerivAt ant ((5 / 32 : ℝ) * x ^ (-(5 / 2 : ℝ))) x := by
        intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hz (by rw [uIcc_of_le hR] at hx; exact hx.1)
        apply ((Real.hasDerivAt_rpow_const (p := (-(3 / 2 : ℝ))) (Or.inl hxpos.ne')).const_mul
          (-(5 / 48 : ℝ))).congr_deriv
        norm_num; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hant (by
        refine ContinuousOn.intervalIntegrable_of_Icc hR ?_
        intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hz hx.1
        exact ((Real.continuousAt_rpow_const _ _ (Or.inl hxpos.ne')).const_mul _).continuousWithinAt)]
      simp only [ant]
      rw [Real.rpow_neg hz.le, Real.rpow_neg (lt_of_lt_of_le hz hR).le]
      have hposR : 0 ≤ (5 / 48 : ℝ) * (R ^ (3 / 2 : ℝ))⁻¹ :=
        mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.rpow_nonneg (hz.trans_le hR).le _))
      linarith [show (5 / 48 : ℝ) * (z ^ (3 / 2 : ℝ))⁻¹ = 5 / (48 * z ^ (3 / 2 : ℝ)) by ring]
    linarith [hftc, hbd, hval]
  refine ⟨?_, hle_zero⟩
  have hlim := htend.sub_const (5 / (48 * z ^ (3 / 2 : ℝ)))
  rw [zero_sub] at hlim
  exact le_of_tendsto hlim ((eventually_ge_atTop z).mono hge_R)

/-- Pointwise decay bound on `ai z` for ALL `z > 0`, used for `airyIntegrand` integrability. -/
theorem ai_upper_bound {z : ℝ} (hz : 0 < z) :
    ai z ≤ (2 * Real.sqrt Real.pi * z ^ (1 / 4 : ℝ))⁻¹ *
      Real.exp (-(2 / 3 : ℝ) * z ^ (3 / 2 : ℝ)) := by
  have hle : aiPrefactor z ≤ 1 := by
    rw [← Real.exp_zero]
    exact (Real.log_le_iff_le_exp (aiPrefactor_pos hz)).mp (log_aiPrefactor_bounds hz).2
  unfold aiPrefactor at hle
  have hpos : 0 < 2 * Real.sqrt Real.pi * z ^ (1 / 4 : ℝ) * Real.exp ((2 / 3 : ℝ) * z ^ (3 / 2 : ℝ)) := by
    positivity
  have h1 : ai z ≤ (2 * Real.sqrt Real.pi * z ^ (1 / 4 : ℝ) * Real.exp ((2 / 3 : ℝ) * z ^ (3 / 2 : ℝ)))⁻¹ := by
    rw [← le_div_iff₀' hpos] at hle
    simpa [one_div] using hle
  refine h1.trans_eq ?_
  rw [mul_inv, ← Real.exp_neg]
  congr 2; ring

end FoldExit.AiryAsymp
