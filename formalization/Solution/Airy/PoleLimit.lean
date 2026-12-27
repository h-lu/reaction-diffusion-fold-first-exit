module

public import Statement
public import Solution.Airy.Asymptotics

/-! # Airy matching asymptotics `(5.5)`, pole limit `(6.1)–(6.3)`, and `polePart`

Pure 1D analysis for `wFun k nu s = (β/k) Ai'(-βs)/Ai(-βs)`, `β = (k*nu)^(1/3)`, `D = ζ/β`:
1. Exact large-negative-`s` asymptotics `(5.5)`.
2. Integrability of `scalarIntegrand` on `Iic s` (`s < D`) and ODE for `zFun`.
3. Direct `s`-variable pole limit for `L(s) = -z(s)/w'(s)` and `H(s) = L(s) + (c/k²) log(w s)`.
4. `polePart_exists` and `polePart_unique_of_χ` for `FoldExit.polePart`.
-/

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory
open FoldExit
open FoldExit.AiryAsymp
set_option autoImplicit false

namespace FoldExit.AiryPole

/-! ### Properties of `standardAiry` at `-ζ` -/

private theorem standardAiry_ai_eq : standardAiry.ai = LongestPeriod.Airy.ai := rfl

theorem standardAiry_ζ_pos : 0 < standardAiry.ζ := standardAiry_ok.2.2.2.1

theorem standardAiry_ai_neg_ζ : standardAiry.ai (-standardAiry.ζ) = 0 := standardAiry_ok.2.2.2.2.1

theorem standardAiry_deriv_pos : 0 < deriv standardAiry.ai (-standardAiry.ζ) := by
  have hne := standardAiry_ok.2.2.2.2.2.1
  have hpos := standardAiry_ok.2.2.2.2.2.2
  have hd := (standardAiry_ok.1 (-standardAiry.ζ)).1
  have hnn : 0 ≤ deriv standardAiry.ai (-standardAiry.ζ) := by
    refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hhp : 0 < h := hh
    simp only [smul_eq_mul, standardAiry_ai_neg_ζ, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hhp.le) (hpos _ (by linarith)).le
  exact lt_of_le_of_ne hnn hne.symm

theorem standardAiry_pos_of_lt {s : ℝ} (h : s < standardAiry.ζ) : 0 < standardAiry.ai (-s) :=
  standardAiry_ok.2.2.2.2.2.2 (-s) (by linarith)

theorem ai_continuous : Continuous standardAiry.ai :=
  continuous_iff_continuousAt.mpr fun s => (standardAiry_ok.1 s).1.continuousAt

theorem ai_deriv_continuous : Continuous (deriv standardAiry.ai) :=
  continuous_iff_continuousAt.mpr fun s => (standardAiry_ok.1 s).2.continuousAt

/-- Near `z₀ = -ζ`, `Ai(z) = d*(z + ζ) + O((z + ζ)^3)` and `Ai'(z) = d + O((z + ζ)^2)`. -/
theorem ai_taylor_at_pole :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ z ∈ Icc (-standardAiry.ζ) (-standardAiry.ζ + δ),
      let r := z + standardAiry.ζ
      let d := deriv standardAiry.ai (-standardAiry.ζ)
      |standardAiry.ai z - d * r| ≤ C * r ^ 3 ∧ |deriv standardAiry.ai z - d| ≤ C * r ^ 2 := by
  set z₀ := -standardAiry.ζ
  set d := deriv standardAiry.ai z₀
  set B := |z₀| + 1
  have hB : 0 < B := by positivity
  obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc (a := z₀) (b := z₀ + 1)).image_of_continuousOn
    ai_continuous.abs.continuousOn).bddAbove
  set M := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htb : ∀ t ∈ Icc z₀ (z₀ + 1), |t| ≤ B := fun t ht => by
    have := abs_add_le z₀ (t - z₀)
    rw [show z₀ + (t - z₀) = t by ring, abs_of_nonneg (sub_nonneg.mpr ht.1)] at this
    linarith [ht.2]
  have hai_lin : ∀ t ∈ Icc z₀ (z₀ + 1), |standardAiry.ai t| ≤ (|d| + B * M) * (t - z₀) := by
    intro t ht
    have hd_bd : ∀ u ∈ Icc z₀ t, |deriv standardAiry.ai u| ≤ |d| + B * M := by
      intro u hu
      have hftc : deriv standardAiry.ai u - d = ∫ x in z₀..u, x * standardAiry.ai x :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (standardAiry_ok.1 x).2)
          ((continuous_id.mul ai_continuous).intervalIntegrable z₀ u)).symm
      have h1 : |deriv standardAiry.ai u - d| ≤ B * M * (u - z₀) := by
        rw [hftc]
        calc |∫ x in z₀..u, x * standardAiry.ai x|
            ≤ ∫ x in z₀..u, |x * standardAiry.ai x| := intervalIntegral.abs_integral_le_integral_abs hu.1
          _ ≤ ∫ _ in z₀..u, (B * M) := intervalIntegral.integral_mono_on hu.1
              ((continuous_id.mul ai_continuous).abs.intervalIntegrable z₀ u) intervalIntegrable_const
              fun x hx => by
                have hxm : x ∈ Icc z₀ (z₀ + 1) := ⟨hx.1, hx.2.trans (hu.2.trans ht.2)⟩
                rw [abs_mul]
                exact mul_le_mul (htb x hxm) ((hM₀ ⟨x, hxm, rfl⟩).trans (le_max_left _ _))
                  (abs_nonneg _) hB.le
          _ = B * M * (u - z₀) := by simp; ring
      have htri := abs_add_le d (deriv standardAiry.ai u - d)
      rw [show d + (deriv standardAiry.ai u - d) = deriv standardAiry.ai u by ring] at htri
      nlinarith [hu.2, ht.2, mul_nonneg hB.le hM.le]
    have hftc : standardAiry.ai t = ∫ u in z₀..t, deriv standardAiry.ai u := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => (standardAiry_ok.1 u).1)
        (ai_deriv_continuous.intervalIntegrable z₀ t)
      rw [standardAiry_ai_neg_ζ, sub_zero] at h; exact h.symm
    rw [hftc]
    calc |∫ u in z₀..t, deriv standardAiry.ai u|
        ≤ ∫ u in z₀..t, |deriv standardAiry.ai u| := intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ _ in z₀..t, (|d| + B * M) := intervalIntegral.integral_mono_on ht.1
          (ai_deriv_continuous.abs.intervalIntegrable z₀ t) intervalIntegrable_const hd_bd
      _ = (|d| + B * M) * (t - z₀) := by simp; ring
  set C₀ := B * (|d| + B * M)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hda : ∀ t ∈ Icc z₀ (z₀ + 1), |deriv standardAiry.ai t - d| ≤ C₀ * (t - z₀) ^ 2 := by
    intro t ht
    have hftc : deriv standardAiry.ai t - d = ∫ u in z₀..t, u * standardAiry.ai u :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => (standardAiry_ok.1 u).2)
        ((continuous_id.mul ai_continuous).intervalIntegrable z₀ t)).symm
    rw [hftc]
    calc |∫ u in z₀..t, u * standardAiry.ai u|
        ≤ ∫ u in z₀..t, |u * standardAiry.ai u| := intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ u in z₀..t, C₀ * (u - z₀) := intervalIntegral.integral_mono_on ht.1
          ((continuous_id.mul ai_continuous).abs.intervalIntegrable z₀ t)
          ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable z₀ t)
          fun u hu => by
            have hum : u ∈ Icc z₀ (z₀ + 1) := ⟨hu.1, hu.2.trans ht.2⟩
            rw [abs_mul]
            exact (mul_le_mul (htb u hum) (hai_lin u hum) (abs_nonneg _) hB.le).trans_eq (by ring)
      _ = C₀ * (t - z₀) ^ 2 / 2 := by
          have hant : ∀ u ∈ uIcc z₀ t,
              HasDerivAt (fun x => C₀ * (x - z₀) ^ 2 / 2) (C₀ * (u - z₀)) u :=
            fun u _ => ((((hasDerivAt_id u).sub_const z₀).pow 2).const_mul C₀ |>.div_const 2).congr_deriv
              (by simp; ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hant
            ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable z₀ t)]
          ring
      _ ≤ C₀ * (t - z₀) ^ 2 := by nlinarith [sq_nonneg (t - z₀)]
  refine ⟨1, zero_lt_one, C₀ + 1, by positivity, fun z hz => ?_⟩
  rw [show z + standardAiry.ζ = z - z₀ by simp [z₀]]
  refine ⟨?_, (hda z hz).trans (by nlinarith [sq_nonneg (z - z₀)])⟩
  have hftc : standardAiry.ai z - d * (z - z₀) = ∫ t in z₀..z, (deriv standardAiry.ai t - d) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (standardAiry_ok.1 t).1)
      (ai_deriv_continuous.intervalIntegrable z₀ z)
    rw [standardAiry_ai_neg_ζ, sub_zero] at h
    rw [intervalIntegral.integral_sub (ai_deriv_continuous.intervalIntegrable z₀ z) intervalIntegrable_const, h]
    simp [mul_comm]
  rw [hftc]
  calc |∫ t in z₀..z, (deriv standardAiry.ai t - d)|
      ≤ ∫ t in z₀..z, |deriv standardAiry.ai t - d| := intervalIntegral.abs_integral_le_integral_abs hz.1
    _ ≤ ∫ t in z₀..z, C₀ * (t - z₀) ^ 2 := intervalIntegral.integral_mono_on hz.1
        ((ai_deriv_continuous.sub continuous_const).abs.intervalIntegrable z₀ z)
        ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable z₀ z)
        fun t ht => hda t ⟨ht.1, ht.2.trans hz.2⟩
    _ = C₀ * (z - z₀) ^ 3 / 3 := by
        have hant : ∀ t ∈ uIcc z₀ z,
            HasDerivAt (fun x => C₀ * (x - z₀) ^ 3 / 3) (C₀ * (t - z₀) ^ 2) t :=
          fun t _ => ((((hasDerivAt_id t).sub_const z₀).pow 3).const_mul C₀ |>.div_const 3).congr_deriv
            (by simp; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hant
          ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable z₀ z)]
        ring
    _ ≤ (C₀ + 1) * (z - z₀) ^ 3 := by
        have hr3 : 0 ≤ (z - z₀) ^ 3 := pow_nonneg (sub_nonneg.mpr hz.1) 3
        nlinarith

/-! ### Scalar Airy profile functions -/

def betaOf (k nu : ℝ) : ℝ := η (k * nu)
def delayOf (k nu : ℝ) : ℝ := standardAiry.ζ / betaOf k nu
def yFun (k nu s : ℝ) : ℝ := standardAiry.ai (-betaOf k nu * s)
def wFun (k nu s : ℝ) : ℝ :=
  betaOf k nu / k * (deriv standardAiry.ai (-betaOf k nu * s) / yFun k nu s)
def scaleOf (k nu : ℝ) : ℝ := 2 * Real.sqrt Real.pi * betaOf k nu ^ (1 / 4 : ℝ)
def logYFun (k nu s : ℝ) : ℝ := Real.log (scaleOf k nu * yFun k nu s)
def rFun (k nu c mixed aPsi pval χ s : ℝ) : ℝ :=
  let w := wFun k nu s
  c * w ^ 3 + s * w * mixed + (pval - logYFun k nu s / k * aPsi) + χ
def scalarIntegrand (k nu c mixed aPsi pval χ s : ℝ) : ℝ :=
  (yFun k nu s) ^ 2 * rFun k nu c mixed aPsi pval χ s
def zFun (k nu c mixed aPsi pval χ s : ℝ) : ℝ :=
  (∫ t in Iic s, scalarIntegrand k nu c mixed aPsi pval χ t) / (yFun k nu s) ^ 2

theorem betaOf_pos {k nu : ℝ} (hk : 0 < k) (hnu : 0 < nu) : 0 < betaOf k nu :=
  Real.rpow_pos_of_pos (mul_pos hk hnu) _

theorem betaOf_cube {k nu : ℝ} (hk : 0 < k) (hnu : 0 < nu) : betaOf k nu ^ 3 = k * nu := by
  unfold betaOf η
  rw [← Real.rpow_mul_natCast (mul_pos hk hnu).le]; norm_num

theorem yFun_pos {k nu s : ℝ} (hk : 0 < k) (hnu : 0 < nu) (hs : s < delayOf k nu) :
    0 < yFun k nu s := by
  have hb := betaOf_pos hk hnu
  unfold yFun; rw [neg_mul]
  exact standardAiry_pos_of_lt ((lt_div_iff₀' hb).mp hs)

theorem hasDerivAt_yFun (k nu s : ℝ) :
    HasDerivAt (yFun k nu) (-betaOf k nu * deriv standardAiry.ai (-betaOf k nu * s)) s := by
  have hlin : HasDerivAt (fun t : ℝ => -betaOf k nu * t) (-betaOf k nu) s := by
    simpa using (hasDerivAt_id' s).const_mul (-betaOf k nu)
  exact ((standardAiry_ok.1 (-betaOf k nu * s)).1.comp s hlin).congr_deriv (by ring)

theorem hasDerivAt_wFun {k nu s : ℝ} (hk : 0 < k) (hnu : 0 < nu) (hs : s < delayOf k nu) :
    HasDerivAt (wFun k nu) (k * wFun k nu s ^ 2 + nu * s) s := by
  set b := betaOf k nu
  set z := -b * s
  have hy : standardAiry.ai z ≠ 0 := (yFun_pos hk hnu hs).ne'
  have hlin : HasDerivAt (fun t : ℝ => -b * t) (-b) s := by
    simpa using (hasDerivAt_id' s).const_mul (-b)
  have hnum : HasDerivAt (fun t : ℝ => deriv standardAiry.ai (-b * t))
      (-b * (z * standardAiry.ai z)) s :=
    ((standardAiry_ok.1 z).2.comp s hlin).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ => standardAiry.ai (-b * t))
      (-b * deriv standardAiry.ai z) s := hasDerivAt_yFun k nu s
  have h := (hnum.div hden hy).const_mul (b / k)
  apply h.congr_deriv
  have hbc : b ^ 3 = k * nu := betaOf_cube hk hnu
  have heq : b / k * ((-b * (z * standardAiry.ai z) * standardAiry.ai z -
      deriv standardAiry.ai z * (-b * deriv standardAiry.ai z)) / standardAiry.ai z ^ 2) =
      k * (b / k * (deriv standardAiry.ai z / standardAiry.ai z)) ^ 2 + nu * s := by
    field_simp [hk.ne', hy]
    linear_combination s * standardAiry.ai z ^ 2 * hbc
  exact heq

theorem hasDerivAt_wFun_deriv {k nu s : ℝ} (hk : 0 < k) (hnu : 0 < nu) (hs : s < delayOf k nu) :
    HasDerivAt (deriv (wFun k nu)) (2 * k * wFun k nu s * deriv (wFun k nu) s + nu) s := by
  have hw := hasDerivAt_wFun hk hnu hs
  have heq : deriv (wFun k nu) =ᶠ[𝓝 s] fun t => k * wFun k nu t ^ 2 + nu * t :=
    eventually_of_mem (Iio_mem_nhds hs) fun t ht => (hasDerivAt_wFun hk hnu ht).deriv
  have hd := (((hw.pow 2).const_mul k).add ((hasDerivAt_id' s).const_mul nu)).congr_of_eventuallyEq heq
  exact hd.congr_deriv (by rw [hw.deriv]; ring)

theorem hasDerivAt_logYFun {k nu s : ℝ} (hk : 0 < k) (hnu : 0 < nu) (hs : s < delayOf k nu) :
    HasDerivAt (logYFun k nu) (-k * wFun k nu s) s := by
  have hsc : 0 < scaleOf k nu := by unfold scaleOf; have := betaOf_pos hk hnu; positivity
  have hy := yFun_pos hk hnu hs
  have h := ((hasDerivAt_yFun k nu s).const_mul (scaleOf k nu)).log (mul_pos hsc hy).ne'
  exact h.congr_deriv (by unfold wFun; field_simp [hk.ne', hsc.ne', hy.ne'])

/-! ### Large negative `s` asymptotics `(5.5)` -/

theorem wFun_neg_bounds {k nu M : ℝ} (hk : 0 < k) (hnu : 0 < nu) (hM : 0 < M) :
    let b := betaOf k nu
    let err := wFun k nu (-M) + Real.sqrt (nu / k) * Real.sqrt M + (4 * k * M)⁻¹;
    0 ≤ err ∧ err ≤ 5 / (32 * k * b ^ (3 / 2 : ℝ) * M ^ (5 / 2 : ℝ)) := by
  intro b err
  have hb : 0 < b := betaOf_pos hk hnu
  set z := b * M
  have hz : 0 < z := mul_pos hb hM
  have hrate := rateRem_bounds hz
  have hb_sqrt : b / k * Real.sqrt b = Real.sqrt (nu / k) := by
    refine ((Real.sqrt_eq_iff_eq_sq (div_nonneg hnu.le hk.le) (by positivity)).mpr ?_).symm
    rw [mul_pow, div_pow, Real.sq_sqrt hb.le]
    field_simp [hk.ne']; nlinarith [betaOf_cube hk hnu]
  have hrel : err = -(b / k) * rateRem z := by
    have h1 : b / k * (Real.sqrt b * Real.sqrt M) = Real.sqrt (nu / k) * Real.sqrt M := by
      rw [← mul_assoc, hb_sqrt]
    have h2 : b / k * (4 * z)⁻¹ = (4 * k * M)⁻¹ := by simp only [z]; field_simp [hb.ne', hk.ne', hM.ne']
    have hsq : Real.sqrt z = Real.sqrt b * Real.sqrt M := Real.sqrt_mul hb.le M
    have hbm : -betaOf k nu * -M = z := by simp only [b, z]; ring
    simp only [err, wFun, yFun, rateRem, logRate, standardAiry_ai_eq, hbm, hsq, ← h1, ← h2]
    ring
  rw [hrel]
  refine ⟨by nlinarith [hrate.2, div_pos hb hk], ?_⟩
  have hmul : -(b / k) * rateRem z ≤ (b / k) * (5 / (32 * z ^ (5 / 2 : ℝ))) := by
    nlinarith [hrate.1, div_pos hb hk]
  refine hmul.trans_eq ?_
  have hzpow : z ^ (5 / 2 : ℝ) = b ^ (5 / 2 : ℝ) * M ^ (5 / 2 : ℝ) := Real.mul_rpow hb.le hM.le
  have hbpow : b / b ^ (5 / 2 : ℝ) = (b ^ (3 / 2 : ℝ))⁻¹ := by
    calc b / b ^ (5 / 2 : ℝ) = b ^ (1 : ℝ) / b ^ (5 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = b ^ ((1 : ℝ) - 5 / 2) := (Real.rpow_sub hb _ _).symm
      _ = (b ^ (3 / 2 : ℝ))⁻¹ := by norm_num; rw [Real.rpow_neg hb.le]
  rw [hzpow]
  have hb52 : b ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hb32 : b ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hmp : M ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
  calc b / k * (5 / (32 * (b ^ (5 / 2 : ℝ) * M ^ (5 / 2 : ℝ))))
      = (b / b ^ (5 / 2 : ℝ)) * (5 / (32 * k * M ^ (5 / 2 : ℝ))) := by field_simp [hk.ne', hb52, hmp]
    _ = (b ^ (3 / 2 : ℝ))⁻¹ * (5 / (32 * k * M ^ (5 / 2 : ℝ))) := by rw [hbpow]
    _ = 5 / (32 * k * b ^ (3 / 2 : ℝ) * M ^ (5 / 2 : ℝ)) := by field_simp [hk.ne', hb32, hmp]

theorem logYFun_neg_bounds {k nu M : ℝ} (hk : 0 < k) (hnu : 0 < nu) (hM : 0 < M) :
    let b := betaOf k nu
    let err := logYFun k nu (-M) + (2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ) +
      (1 / 4 : ℝ) * Real.log M;
    -(5 / (48 * b ^ (3 / 2 : ℝ) * M ^ (3 / 2 : ℝ))) ≤ err ∧ err ≤ 0 := by
  intro b err
  have hb : 0 < b := betaOf_pos hk hnu
  set z := b * M
  have hz : 0 < z := mul_pos hb hM
  have hlog := log_aiPrefactor_bounds hz
  have hb32 : b ^ (3 / 2 : ℝ) = Real.sqrt (k * nu) := by
    refine ((Real.sqrt_eq_iff_eq_sq (mul_pos hk hnu).le (Real.rpow_pos_of_pos hb _).le).mpr ?_).symm
    rw [← Real.rpow_mul_natCast hb.le]; norm_num; exact (betaOf_cube hk hnu).symm
  have hrel : err = Real.log (aiPrefactor z) := by
    have hya : 0 < LongestPeriod.Airy.ai z := ai_pos_of_nonneg hz.le
    have hbp : 0 < b ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hb _
    have hmp : 0 < M ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hM _
    have hpi : 0 < 2 * Real.sqrt Real.pi := by positivity
    have h1 : logYFun k nu (-M) =
        Real.log (2 * Real.sqrt Real.pi) + Real.log (b ^ (1 / 4 : ℝ)) + Real.log (LongestPeriod.Airy.ai z) := by
      unfold logYFun scaleOf yFun
      rw [standardAiry_ai_eq, show -betaOf k nu * -M = z by simp only [b, z]; ring,
        Real.log_mul (mul_pos hpi hbp).ne' hya.ne', Real.log_mul hpi.ne' hbp.ne']
    have h2 : Real.log (aiPrefactor z) =
        Real.log (2 * Real.sqrt Real.pi) + Real.log (b ^ (1 / 4 : ℝ)) + (1 / 4 : ℝ) * Real.log M +
          (2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ) + Real.log (LongestPeriod.Airy.ai z) := by
      unfold aiPrefactor
      have hz4 : 0 < z ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hz _
      rw [Real.log_mul (by positivity) hya.ne',
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul hpi.ne' hz4.ne',
        Real.log_exp, Real.mul_rpow hb.le hM.le,
        Real.log_mul hbp.ne' hmp.ne', Real.log_rpow hM,
        Real.mul_rpow hb.le hM.le, hb32]
      ring
    unfold err; linarith
  rw [hrel]
  have hz32 : z ^ (3 / 2 : ℝ) = b ^ (3 / 2 : ℝ) * M ^ (3 / 2 : ℝ) := Real.mul_rpow hb.le hM.le
  rw [show 48 * b ^ (3 / 2 : ℝ) * M ^ (3 / 2 : ℝ) = 48 * z ^ (3 / 2 : ℝ) by rw [hz32]; ring]
  exact hlog

/-! ### Integrability on `Iic s` (`s < D`) and ODE for `zFun` -/

theorem scalarIntegrand_continuousOn {k nu c mixed aPsi pval χ : ℝ}
    (hk : 0 < k) (hnu : 0 < nu) :
    ContinuousOn (scalarIntegrand k nu c mixed aPsi pval χ) (Iio (delayOf k nu)) := by
  intro s hs
  have hy := (hasDerivAt_yFun k nu s).continuousAt
  have hw := (hasDerivAt_wFun hk hnu hs).continuousAt
  have hl := (hasDerivAt_logYFun hk hnu hs).continuousAt
  unfold scalarIntegrand rFun
  exact ((hy.pow 2).mul ((((continuousAt_const.mul (hw.pow 3)).add
    ((continuousAt_id.mul hw).mul continuousAt_const)).add
    (continuousAt_const.sub ((hl.div_const k).mul continuousAt_const))).add continuousAt_const)).continuousWithinAt

private lemma wFun_neg_abs_le {k nu M : ℝ} (hk : 0 < k) (hnu : 0 < nu) (hM : 1 ≤ M) :
    |wFun k nu (-M)| ≤
      (Real.sqrt (nu / k) + (4 * k)⁻¹ + 5 / (32 * k * betaOf k nu ^ (3 / 2 : ℝ))) * M ^ (1 / 2 : ℝ) := by
  have hb := betaOf_pos hk hnu
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hb32 : 0 < betaOf k nu ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hb _
  have hM12 : 1 ≤ M ^ (1 / 2 : ℝ) := Real.one_le_rpow hM (by norm_num)
  have hM52 : 1 ≤ M ^ (5 / 2 : ℝ) := Real.one_le_rpow hM (by norm_num)
  have hw := wFun_neg_bounds hk hnu hMp
  have he : |wFun k nu (-M) + Real.sqrt (nu / k) * Real.sqrt M + (4 * k * M)⁻¹| ≤
      5 / (32 * k * betaOf k nu ^ (3 / 2 : ℝ)) := by
    rw [abs_of_nonneg hw.1]
    exact hw.2.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (le_mul_of_one_le_right (by positivity) hM52))
  have h4 : (4 * k * M)⁻¹ ≤ (4 * k)⁻¹ :=
    inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) hM)
  have ht1 := abs_sub (wFun k nu (-M) + Real.sqrt (nu / k) * Real.sqrt M + (4 * k * M)⁻¹ -
    Real.sqrt (nu / k) * Real.sqrt M) ((4 * k * M)⁻¹)
  have ht2 := abs_sub (wFun k nu (-M) + Real.sqrt (nu / k) * Real.sqrt M + (4 * k * M)⁻¹)
    (Real.sqrt (nu / k) * Real.sqrt M)
  have h4nn : 0 ≤ (4 * k * M)⁻¹ := inv_nonneg.mpr (by positivity)
  have hsnn : 0 ≤ Real.sqrt (nu / k) * Real.sqrt M := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [abs_of_nonneg h4nn] at ht1
  rw [abs_of_nonneg hsnn, Real.sqrt_eq_rpow M] at ht2
  have hsub : wFun k nu (-M) + Real.sqrt (nu / k) * Real.sqrt M + (4 * k * M)⁻¹ -
    Real.sqrt (nu / k) * Real.sqrt M - (4 * k * M)⁻¹ = wFun k nu (-M) := by ring
  rw [hsub] at ht1
  have hsum : |wFun k nu (-M)| ≤
      Real.sqrt (nu / k) * M ^ (1 / 2 : ℝ) + (4 * k)⁻¹ + 5 / (32 * k * betaOf k nu ^ (3 / 2 : ℝ)) := by
    have h1 : |wFun k nu (-M)| ≤
        |wFun k nu (-M) + Real.sqrt (nu / k) * M ^ (1 / 2 : ℝ) + (4 * k * M)⁻¹| +
        Real.sqrt (nu / k) * M ^ (1 / 2 : ℝ) + (4 * k * M)⁻¹ := by
      rw [← Real.sqrt_eq_rpow M] at ht2 ⊢; linarith
    rw [← Real.sqrt_eq_rpow M] at h1 ⊢
    linarith [h1, he, h4]
  have htail_nn : 0 ≤ (4 * k)⁻¹ + 5 / (32 * k * betaOf k nu ^ (3 / 2 : ℝ)) := by positivity
  nlinarith [hsum, hM12, htail_nn]

private lemma logYFun_neg_abs_le {k nu M : ℝ} (hk : 0 < k) (hnu : 0 < nu) (hM : 1 ≤ M) :
    |logYFun k nu (-M)| ≤
      ((2 / 3 : ℝ) * Real.sqrt (k * nu) + 1 / 4 + 5 / (48 * betaOf k nu ^ (3 / 2 : ℝ))) * M ^ (3 / 2 : ℝ) := by
  have hb := betaOf_pos hk hnu
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hb32 : 0 < betaOf k nu ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hb _
  have hM32 : 1 ≤ M ^ (3 / 2 : ℝ) := Real.one_le_rpow hM (by norm_num)
  have hl := logYFun_neg_bounds hk hnu hMp
  have he : |logYFun k nu (-M) + (2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ) +
      (1 / 4 : ℝ) * Real.log M| ≤ 5 / (48 * betaOf k nu ^ (3 / 2 : ℝ)) := by
    rw [abs_le]
    have hb1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5) (by positivity)
      (le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 48 * betaOf k nu ^ (3 / 2 : ℝ)) hM32)
    exact ⟨by linarith [hl.1, hb1], by linarith [hl.2, show (0 : ℝ) ≤ 5 / (48 * betaOf k nu ^ (3 / 2 : ℝ)) by positivity]⟩
  have hlogM : Real.log M ≤ M ^ (3 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hMp
    have h2 : M ≤ M ^ (3 / 2 : ℝ) :=
      (Real.rpow_one M).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM (by norm_num))
    linarith
  have ht1 := abs_sub (logYFun k nu (-M) + (2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ) +
    (1 / 4 : ℝ) * Real.log M - (2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ)) ((1 / 4 : ℝ) * Real.log M)
  have ht2 := abs_sub (logYFun k nu (-M) + (2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ) +
    (1 / 4 : ℝ) * Real.log M) ((2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ))
  have hsub : logYFun k nu (-M) + (2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ) +
    (1 / 4 : ℝ) * Real.log M - (2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ) -
    (1 / 4 : ℝ) * Real.log M = logYFun k nu (-M) := by ring
  rw [hsub] at ht1
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hM))] at ht1
  have h2nn : 0 ≤ (2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hMp.le _)
  have hsum : |logYFun k nu (-M)| ≤ (2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ) +
      (1 / 4 : ℝ) * M ^ (3 / 2 : ℝ) + 5 / (48 * betaOf k nu ^ (3 / 2 : ℝ)) := by
    have hmid := abs_add_le
      (logYFun k nu (-M) + (2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ) + (1 / 4 : ℝ) * Real.log M)
      (-((2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ)))
    rw [abs_neg, abs_of_nonneg h2nn] at hmid
    have heq : logYFun k nu (-M) + (2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ) +
        (1 / 4 : ℝ) * Real.log M - (2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ) =
        logYFun k nu (-M) + (2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ) +
        (1 / 4 : ℝ) * Real.log M + -((2 / 3 : ℝ) * Real.sqrt (k * nu) * M ^ (3 / 2 : ℝ)) := by ring
    rw [heq] at ht1
    linarith [ht1, hmid, he, hlogM]
  have h5nn : 0 ≤ 5 / (48 * betaOf k nu ^ (3 / 2 : ℝ)) := by positivity
  nlinarith [hsum, hM32, h5nn]

private lemma yFun_sq_neg_le {k nu M : ℝ} (hk : 0 < k) (hnu : 0 < nu) (hM : 1 ≤ M) :
    let b := betaOf k nu
    let A := (4 / 3 : ℝ) * b ^ (3 / 2 : ℝ);
    (yFun k nu (-M)) ^ 2 ≤ (4 * Real.pi * b ^ (1 / 2 : ℝ))⁻¹ * M ^ (-(1 / 2 : ℝ)) * Real.exp (-A * M) := by
  intro b A
  have hb := betaOf_pos hk hnu
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hb12 : 0 < b ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hb _
  have hb32 : 0 < b ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hb _
  have hpos : 0 < yFun k nu (-M) :=
    yFun_pos hk hnu (by have : 0 < delayOf k nu := div_pos standardAiry_ζ_pos hb; linarith)
  have hub : yFun k nu (-M) ≤ (2 * Real.sqrt Real.pi * (b * M) ^ (1 / 4 : ℝ))⁻¹ *
      Real.exp (-(2 / 3 : ℝ) * (b * M) ^ (3 / 2 : ℝ)) := by
    unfold yFun; rw [standardAiry_ai_eq, show -betaOf k nu * -M = b * M by simp only [b]; ring]
    exact ai_upper_bound (mul_pos hb hMp)
  have hsq := pow_le_pow_left₀ hpos.le hub 2
  have hpi : (2 * Real.sqrt Real.pi) ^ 2 = 4 * Real.pi := by
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num
  have hp1 : ((b * M) ^ (1 / 4 : ℝ)) ^ 2 = b ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast (mul_pos hb hMp).le,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, Real.mul_rpow hb.le hMp.le]
  have hp2 : (Real.exp (-(2 / 3 : ℝ) * (b * M) ^ (3 / 2 : ℝ))) ^ 2 =
      Real.exp (-A * M ^ (3 / 2 : ℝ)) := by
    rw [← Real.exp_nat_mul, Real.mul_rpow hb.le hMp.le]; congr 1; simp only [A]; ring
  rw [mul_pow, inv_pow, mul_pow, hpi, hp1, hp2] at hsq
  have hM32_ge : M ≤ M ^ (3 / 2 : ℝ) :=
    (Real.rpow_one M).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM (by norm_num))
  have hexp := Real.exp_le_exp.mpr (by nlinarith [show 0 < A by positivity] : -A * M ^ (3 / 2 : ℝ) ≤ -A * M)
  have hcoef_nn : 0 ≤ (4 * Real.pi * (b ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)))⁻¹ :=
    inv_nonneg.mpr (by have := Real.rpow_pos_of_pos hMp (1 / 2 : ℝ); positivity)
  calc (yFun k nu (-M)) ^ 2
      ≤ (4 * Real.pi * (b ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)))⁻¹ * Real.exp (-A * M ^ (3 / 2 : ℝ)) := hsq
    _ ≤ (4 * Real.pi * (b ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)))⁻¹ * Real.exp (-A * M) :=
        mul_le_mul_of_nonneg_left hexp hcoef_nn
    _ = (4 * Real.pi * b ^ (1 / 2 : ℝ))⁻¹ * M ^ (-(1 / 2 : ℝ)) * Real.exp (-A * M) := by
        rw [Real.rpow_neg hMp.le]; ring

theorem scalarIntegrand_integrableOn_Iic {k nu c mixed aPsi pval χ s : ℝ}
    (hk : 0 < k) (hnu : 0 < nu) (hs : s < delayOf k nu) :
    IntegrableOn (scalarIntegrand k nu c mixed aPsi pval χ) (Iic s) := by
  have hcont := scalarIntegrand_continuousOn (c := c) (mixed := mixed) (aPsi := aPsi)
    (pval := pval) (χ := χ) hk hnu
  set b := betaOf k nu
  have hb := betaOf_pos hk hnu
  have hb12 : 0 < b ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hb _
  have hb32 : 0 < b ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hb _
  set Cw := Real.sqrt (nu / k) + (4 * k)⁻¹ + 5 / (32 * k * b ^ (3 / 2 : ℝ))
  set Cl := (2 / 3 : ℝ) * Real.sqrt (k * nu) + 1 / 4 + 5 / (48 * b ^ (3 / 2 : ℝ))
  set Cr := |c| * Cw ^ 3 + |mixed| * Cw + |aPsi| / k * Cl + |pval| + |χ|
  set A := (4 / 3 : ℝ) * b ^ (3 / 2 : ℝ)
  set K := Cr / (4 * Real.pi * b ^ (1 / 2 : ℝ))
  have htail : IntegrableOn (scalarIntegrand k nu c mixed aPsi pval χ) (Iic (-1 : ℝ)) := by
    have hdom_pos : IntegrableOn (fun M : ℝ => K * (M * Real.exp (-A * M))) (Ici 1) := by
      have h1 : IntegrableOn (fun M : ℝ => K * (Real.exp (-A * M) * M ^ (1 : ℝ))) (Ici 1) :=
        ((integrableOn_exp_rpow A (mul_pos (by norm_num) hb32) 1 (by norm_num)).mono_set
          (Ici_subset_Ioi.mpr zero_lt_one)).const_mul K
      exact h1.congr_fun (fun M _ => by dsimp only; rw [Real.rpow_one]; ring) measurableSet_Ici
    have hdom : IntegrableOn (fun t : ℝ => K * ((-t) * Real.exp (A * t))) (Iic (-1)) := by
      have h : IntegrableOn (fun t : ℝ => K * ((-t) * Real.exp (-A * (-t)))) (Neg.neg ⁻¹' Ici (1 : ℝ)) :=
        hdom_pos.comp_neg
      have heq : (Neg.neg ⁻¹' Ici (1 : ℝ) : Set ℝ) = Iic (-1) := by ext x; simp
      rw [heq] at h
      exact h.congr_fun (fun t _ => by simp only [neg_mul, mul_neg, neg_neg]) measurableSet_Iic
    have hd_pos : 0 < delayOf k nu := div_pos standardAiry_ζ_pos hb
    have hle_d : Iic (-1 : ℝ) ⊆ Iio (delayOf k nu) := fun t ht => lt_of_le_of_lt ht (by linarith)
    refine hdom.mono' ((hcont.mono hle_d).aestronglyMeasurable measurableSet_Iic)
      ((ae_restrict_mem measurableSet_Iic).mono fun t ht => ?_)
    set M := -t
    have hM : 1 ≤ M := by have : t ≤ -1 := ht; linarith
    have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
    have hM32 : 1 ≤ M ^ (3 / 2 : ℝ) := Real.one_le_rpow hM (by norm_num)
    have hw_abs : |wFun k nu (-M)| ≤ Cw * M ^ (1 / 2 : ℝ) := wFun_neg_abs_le hk hnu hM
    have hl_abs : |logYFun k nu (-M)| ≤ Cl * M ^ (3 / 2 : ℝ) := logYFun_neg_abs_le hk hnu hM
    have hr_abs : |rFun k nu c mixed aPsi pval χ (-M)| ≤ Cr * M ^ (3 / 2 : ℝ) := by
      have hw3 : |c * wFun k nu (-M) ^ 3| ≤ |c| * Cw ^ 3 * M ^ (3 / 2 : ℝ) := by
        rw [abs_mul, abs_pow]
        have hp := pow_le_pow_left₀ (abs_nonneg _) hw_abs 3
        rw [mul_pow, ← Real.rpow_mul_natCast hMp.le,
          show (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) = 3 / 2 by norm_num] at hp
        exact (mul_le_mul_of_nonneg_left hp (abs_nonneg c)).trans_eq (by ring)
      have hsw : |(-M) * wFun k nu (-M) * mixed| ≤ |mixed| * Cw * M ^ (3 / 2 : ℝ) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hMp]
        have hmp : M * M ^ (1 / 2 : ℝ) = M ^ (3 / 2 : ℝ) := by
          calc M * M ^ (1 / 2 : ℝ) = M ^ (1 : ℝ) * M ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
            _ = M ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hMp]; norm_num
        calc M * |wFun k nu (-M)| * |mixed| ≤ M * (Cw * M ^ (1 / 2 : ℝ)) * |mixed| := by gcongr
          _ = |mixed| * Cw * M ^ (3 / 2 : ℝ) := by rw [← hmp]; ring
      have hla : |pval - logYFun k nu (-M) / k * aPsi| ≤ (|pval| + |aPsi| / k * Cl) * M ^ (3 / 2 : ℝ) := by
        have h := abs_sub pval (logYFun k nu (-M) / k * aPsi)
        rw [abs_mul, abs_div, abs_of_pos hk] at h
        have h1 : |pval| ≤ |pval| * M ^ (3 / 2 : ℝ) := le_mul_of_one_le_right (abs_nonneg _) hM32
        have h2 : |logYFun k nu (-M)| / k * |aPsi| ≤ |aPsi| / k * (Cl * M ^ (3 / 2 : ℝ)) := by
          calc _ = |aPsi| / k * |logYFun k nu (-M)| := by ring
            _ ≤ |aPsi| / k * (Cl * M ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hl_abs (by positivity)
        linarith
      unfold rFun
      have h1 := abs_add_le (c * wFun k nu (-M) ^ 3 + -M * wFun k nu (-M) * mixed +
        (pval - logYFun k nu (-M) / k * aPsi)) χ
      have h2 := abs_add_le (c * wFun k nu (-M) ^ 3 + -M * wFun k nu (-M) * mixed)
        (pval - logYFun k nu (-M) / k * aPsi)
      have h3 := abs_add_le (c * wFun k nu (-M) ^ 3) (-M * wFun k nu (-M) * mixed)
      have hχ : |χ| ≤ |χ| * M ^ (3 / 2 : ℝ) := le_mul_of_one_le_right (abs_nonneg _) hM32
      have : |c| * Cw ^ 3 * M ^ (3 / 2 : ℝ) + |mixed| * Cw * M ^ (3 / 2 : ℝ) +
          (|pval| + |aPsi| / k * Cl) * M ^ (3 / 2 : ℝ) + |χ| * M ^ (3 / 2 : ℝ) = Cr * M ^ (3 / 2 : ℝ) := by
        simp only [Cr]; ring
      linarith
    have hya_sq := yFun_sq_neg_le hk hnu hM
    have hMpow : M ^ (-(1 / 2 : ℝ)) * M ^ (3 / 2 : ℝ) = M := by rw [← Real.rpow_add hMp]; norm_num
    rw [Real.norm_eq_abs]; unfold scalarIntegrand
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hM_eq : t = -M := by simp [M]
    calc (yFun k nu t) ^ 2 * |rFun k nu c mixed aPsi pval χ t|
        = (yFun k nu (-M)) ^ 2 * |rFun k nu c mixed aPsi pval χ (-M)| := by rw [← hM_eq]
      _ ≤ ((4 * Real.pi * b ^ (1 / 2 : ℝ))⁻¹ * M ^ (-(1 / 2 : ℝ)) * Real.exp (-A * M)) *
          (Cr * M ^ (3 / 2 : ℝ)) := mul_le_mul hya_sq hr_abs (abs_nonneg _) (by positivity)
      _ = K * ((M ^ (-(1 / 2 : ℝ)) * M ^ (3 / 2 : ℝ)) * Real.exp (-A * M)) := by simp only [K]; ring
      _ = K * (M * Real.exp (-A * M)) := by rw [hMpow]
      _ = K * ((-t) * Real.exp (A * t)) := by rw [show -A * M = A * t by simp [M]]
  by_cases hs1 : s ≤ -1
  · exact htail.mono_set (Iic_subset_Iic.mpr hs1)
  · have hcomp : IntegrableOn (scalarIntegrand k nu c mixed aPsi pval χ) (Icc (-1) s) :=
      (hcont.mono fun t ht => lt_of_le_of_lt (mem_Icc.mp ht).2 hs).integrableOn_Icc
    exact (htail.union hcomp).mono_set fun t ht => by
      by_cases h : t ≤ -1
      · exact Or.inl h
      · exact Or.inr ⟨le_of_not_ge h, mem_Iic.mp ht⟩

theorem hasDerivAt_integral_Iic {f : ℝ → ℝ} {a s : ℝ}
    (hcont : ContinuousOn f (Iio a)) (hint : ∀ t < a, IntegrableOn f (Iic t)) (hs : s < a) :
    HasDerivAt (fun x => ∫ t in Iic x, f t) (f s) s := by
  set s₀ := s - 1
  have hs₀ : s₀ < s := by linarith
  have hmem : Ioo s₀ ((s + a) / 2) ∈ 𝓝 s := Ioo_mem_nhds hs₀ (by linarith)
  have hsplit : ∀ x ∈ Ioo s₀ ((s + a) / 2),
      ∫ t in Iic x, f t = (∫ t in Iic s₀, f t) + ∫ t in s₀..x, f t := fun x hx => by
    rw [intervalIntegral.integral_of_le hx.1.le, ← Iic_union_Ioc_eq_Iic hx.1.le,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (hint s₀ (by linarith)) ((hint x (by linarith [hx.2])).mono_set Ioc_subset_Iic_self)]
  have hcat := hcont.continuousAt (Iio_mem_nhds hs)
  have hsub : uIcc s₀ s ⊆ Iio a := fun t ht => by
    rw [uIcc_of_le hs₀.le] at ht; exact lt_of_le_of_lt ht.2 hs
  have hftc := intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono hsub).intervalIntegrable)
    (hcont.stronglyMeasurableAtFilter isOpen_Iio s hs) hcat
  have hconst : HasDerivAt (fun x => (∫ t in Iic s₀, f t) + ∫ t in s₀..x, f t) (f s) s := by
    simpa using hftc.const_add (∫ t in Iic s₀, f t)
  exact hconst.congr_of_eventuallyEq (eventually_of_mem hmem hsplit)

theorem hasDerivAt_zFun {k nu c mixed aPsi pval χ s : ℝ}
    (hk : 0 < k) (hnu : 0 < nu) (hs : s < delayOf k nu) :
    HasDerivAt (zFun k nu c mixed aPsi pval χ)
      (2 * k * wFun k nu s * zFun k nu c mixed aPsi pval χ s +
        rFun k nu c mixed aPsi pval χ s) s := by
  have hy := (yFun_pos hk hnu hs).ne'
  have hnum := hasDerivAt_integral_Iic
    (scalarIntegrand_continuousOn (c := c) (mixed := mixed) (aPsi := aPsi) (pval := pval) (χ := χ) hk hnu)
    (fun t ht => scalarIntegrand_integrableOn_Iic hk hnu ht) hs
  have h := hnum.div ((hasDerivAt_yFun k nu s).pow 2) (pow_ne_zero 2 hy)
  refine h.congr_deriv ?_
  have hy' : yFun k nu s ≠ 0 := hy
  change (yFun k nu s ^ 2 * rFun k nu c mixed aPsi pval χ s * (yFun k nu ^ 2) s -
      (∫ t in Iic s, scalarIntegrand k nu c mixed aPsi pval χ t) *
        (↑2 * yFun k nu s ^ (2 - 1) * (-betaOf k nu * deriv standardAiry.ai (-betaOf k nu * s)))) /
      ((yFun k nu ^ 2) s) ^ 2 =
    2 * k * (betaOf k nu / k * (deriv standardAiry.ai (-betaOf k nu * s) / yFun k nu s)) *
      ((∫ t in Iic s, scalarIntegrand k nu c mixed aPsi pval χ t) / yFun k nu s ^ 2) +
    rFun k nu c mixed aPsi pval χ s
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one]
  field_simp [hk.ne', hy']; ring

/-! ### Pole asymptotics and `s`-variable proof of `(6.1)–(6.3)` -/

theorem wFun_pole_bounds {k nu : ℝ} (hk : 0 < k) (hnu : 0 < nu) :
    let D := delayOf k nu
    Tendsto (wFun k nu) (𝓝[<] D) atTop ∧
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ),
      ∀ s ∈ Ico (D - δ) D,
        let r := D - s;
        (2 * k * r)⁻¹ ≤ wFun k nu s ∧ wFun k nu s ≤ 2 / (k * r) ∧
        (4 * k * r ^ 2)⁻¹ ≤ deriv (wFun k nu) s ∧ deriv (wFun k nu) s ≤ 3 / (k * r ^ 2) ∧
        m₁ * r ≤ scaleOf k nu * yFun k nu s ∧ scaleOf k nu * yFun k nu s ≤ m₂ * r := by
  intro D
  set b := betaOf k nu
  have hb : 0 < b := betaOf_pos hk hnu
  set d := deriv standardAiry.ai (-standardAiry.ζ)
  have hd : 0 < d := standardAiry_deriv_pos
  have hsc : 0 < scaleOf k nu := by unfold scaleOf; positivity
  obtain ⟨δ₀, hδ₀, C₀, hC₀, htaylor⟩ := ai_taylor_at_pole
  set C₁ := 4 * C₀ * b ^ 2 / (k * d)
  have hC₁ : 0 < C₁ := by positivity
  have hD_pos : 0 < D := div_pos standardAiry_ζ_pos hb
  set δ := min (δ₀ / b) (min (Real.sqrt (d / (2 * C₀)) / b)
    (min (Real.sqrt (1 / (2 * k * C₁))) (min (Real.sqrt (1 / (4 * k * (nu * D + 1)))) (min D (1 / 4)))))
  have hδ : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 2 := (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans
    (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_right _ _))))).trans_lt (by norm_num)
  have hmain : ∀ s ∈ Ico (D - δ) D,
      let r := D - s;
      (2 * k * r)⁻¹ ≤ wFun k nu s ∧ wFun k nu s ≤ 2 / (k * r) ∧
      (4 * k * r ^ 2)⁻¹ ≤ deriv (wFun k nu) s ∧ deriv (wFun k nu) s ≤ 3 / (k * r ^ 2) ∧
      scaleOf k nu * (d / 2) * b * r ≤ scaleOf k nu * yFun k nu s ∧
      scaleOf k nu * yFun k nu s ≤ scaleOf k nu * (3 * d / 2) * b * r := by
    intro s hs r
    have hr : 0 < r := sub_pos.mpr hs.2
    have hr_le : r ≤ δ := by linarith [hs.1]
    have hbr_le : b * r ≤ δ₀ := (le_div_iff₀' hb).mp (hr_le.trans (min_le_left _ _))
    have hbr_sq : C₀ * (b * r) ^ 2 ≤ d / 2 := by
      have h1 : b * r ≤ Real.sqrt (d / (2 * C₀)) :=
        (le_div_iff₀' hb).mp (hr_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 := pow_le_pow_left₀ (mul_pos hb hr).le h1 2
      rw [Real.sq_sqrt (by positivity)] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hC₀.le
      field_simp [hC₀.ne'] at h3; linarith
    have hz_eq : -b * s = -standardAiry.ζ + b * r := by
      have hζ : b * D = standardAiry.ζ := by simp only [D, delayOf, b]; field_simp [hb.ne']; exact mul_div_cancel_left₀ _ hb.ne'
      calc -b * s = -b * (D - r) := by simp only [r]; ring
        _ = -(b * D) + b * r := by ring
        _ = -standardAiry.ζ + b * r := by rw [hζ]
    have hzm : -b * s ∈ Icc (-standardAiry.ζ) (-standardAiry.ζ + δ₀) := by
      rw [hz_eq]
      have hbp : 0 < b * r := mul_pos hb hr
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hai, hdai⟩ := htaylor _ hzm
    rw [show -b * s + standardAiry.ζ = b * r by rw [hz_eq]; ring] at hai hdai
    have hy_lo : (d / 2) * (b * r) ≤ yFun k nu s := by
      unfold yFun; nlinarith [(abs_le.mp hai).1, hbr_sq, mul_pos hb hr]
    have hy_hi : yFun k nu s ≤ (3 * d / 2) * (b * r) := by
      unfold yFun; nlinarith [(abs_le.mp hai).2, hbr_sq, mul_pos hb hr]
    have hy_pos : 0 < yFun k nu s := lt_of_lt_of_le (by positivity) hy_lo
    have hnum : |deriv standardAiry.ai (-b * s) * (b * r) - yFun k nu s| ≤ 2 * C₀ * (b * r) ^ 3 := by
      unfold yFun
      have heq : deriv standardAiry.ai (-b * s) * (b * r) - standardAiry.ai (-b * s) =
          (deriv standardAiry.ai (-b * s) - d) * (b * r) -
          (standardAiry.ai (-b * s) - d * (b * r)) := by ring
      rw [heq]
      have ht := abs_sub ((deriv standardAiry.ai (-b * s) - d) * (b * r))
        (standardAiry.ai (-b * s) - d * (b * r))
      rw [abs_mul, abs_of_pos (mul_pos hb hr)] at ht
      nlinarith [ht, hai, hdai, mul_pos hb hr]
    have hw_err : |wFun k nu s - (k * r)⁻¹| ≤ C₁ * r := by
      have heq : wFun k nu s - (k * r)⁻¹ =
          (deriv standardAiry.ai (-b * s) * (b * r) - yFun k nu s) / (k * r * yFun k nu s) := by
        change b / k * (deriv standardAiry.ai (-b * s) / yFun k nu s) - (k * r)⁻¹ = _
        field_simp [hk.ne', hr.ne', hy_pos.ne']
      rw [heq, abs_div, abs_of_pos (mul_pos (mul_pos hk hr) hy_pos)]
      have hden : (k * d * b / 2) * r ^ 2 ≤ k * r * yFun k nu s := by nlinarith [hy_lo, mul_pos hk hr]
      calc |deriv standardAiry.ai (-b * s) * (b * r) - yFun k nu s| / (k * r * yFun k nu s)
          ≤ (2 * C₀ * (b * r) ^ 3) / ((k * d * b / 2) * r ^ 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = C₁ * r := by simp only [C₁]; field_simp [hk.ne', hd.ne', hb.ne', hr.ne']; ring
    have hcr : C₁ * r ≤ (2 * k * r)⁻¹ := by
      have h1 : r ≤ Real.sqrt (1 / (2 * k * C₁)) :=
        hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 := pow_le_pow_left₀ hr.le h1 2
      rw [Real.sq_sqrt (by positivity)] at h2
      rw [show (2 * k * r)⁻¹ = 1 / (2 * k * r) by ring, le_div_iff₀ (by positivity)]
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * k * C₁ by positivity)
      field_simp [hk.ne', hC₁.ne'] at h3; linarith
    have hhalf : (k * r)⁻¹ - (2 * k * r)⁻¹ = (2 * k * r)⁻¹ := by field_simp [hk.ne', hr.ne']; ring
    have hw_lo : (2 * k * r)⁻¹ ≤ wFun k nu s := by linarith [(abs_le.mp hw_err).1]
    have hw_hi : wFun k nu s ≤ 2 / (k * r) := by
      have : (k * r)⁻¹ + (2 * k * r)⁻¹ ≤ 2 / (k * r) := by field_simp [hk.ne', hr.ne']; norm_num
      linarith [(abs_le.mp hw_err).2]
    have hnu_bd : 0 ≤ nu * s ∧ nu * s ≤ (4 * k * r ^ 2)⁻¹ := by
      have hD_le : δ ≤ D := (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      refine ⟨mul_nonneg hnu.le (by linarith [hs.1]), ?_⟩
      have h1 : r ≤ Real.sqrt (1 / (4 * k * (nu * D + 1))) :=
        hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have h2 := pow_le_pow_left₀ hr.le h1 2
      rw [Real.sq_sqrt (by positivity)] at h2
      have h3 : nu * D + 1 ≤ (4 * k * r ^ 2)⁻¹ := by
        rw [show (4 * k * r ^ 2)⁻¹ = 1 / (4 * k * r ^ 2) by ring, le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * k * (nu * D + 1) by positivity)
        field_simp [hk.ne'] at this; linarith
      nlinarith [hs.2, hnu]
    have hwd : deriv (wFun k nu) s = k * wFun k nu s ^ 2 + nu * s := (hasDerivAt_wFun hk hnu hs.2).deriv
    have hwd_lo : (4 * k * r ^ 2)⁻¹ ≤ deriv (wFun k nu) s := by
      rw [hwd]
      have hsq : k * ((2 * k * r)⁻¹) ^ 2 ≤ k * wFun k nu s ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw_lo 2) hk.le
      rw [show k * ((2 * k * r)⁻¹) ^ 2 = (4 * k * r ^ 2)⁻¹ by field_simp [hk.ne', hr.ne']; ring] at hsq
      linarith [hnu_bd.1]
    have hwd_hi : deriv (wFun k nu) s ≤ 3 / (k * r ^ 2) := by
      rw [hwd]
      have hw_nn : 0 ≤ wFun k nu s := (inv_pos.mpr (by positivity)).le.trans hw_lo
      have hsq : k * wFun k nu s ^ 2 ≤ k * ((k * r)⁻¹ + (2 * k * r)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw_nn (by linarith [(abs_le.mp hw_err).2]) 2) hk.le
      have h2 : k * ((k * r)⁻¹ + (2 * k * r)⁻¹) ^ 2 = 9 / (4 * k * r ^ 2) := by
        field_simp [hk.ne', hr.ne']; ring
      have h3 : 9 / (4 * k * r ^ 2) + (4 * k * r ^ 2)⁻¹ ≤ 3 / (k * r ^ 2) := by
        field_simp [hk.ne', hr.ne']; norm_num
      linarith [hsq, h2, hnu_bd.2, h3]
    have h1 : scaleOf k nu * (d / 2) * b * r ≤ scaleOf k nu * yFun k nu s :=
      (mul_le_mul_of_nonneg_left hy_lo hsc.le).trans_eq' (by ring)
    have h2 : scaleOf k nu * yFun k nu s ≤ scaleOf k nu * (3 * d / 2) * b * r :=
      (mul_le_mul_of_nonneg_left hy_hi hsc.le).trans_eq (by ring)
    exact ⟨hw_lo, hw_hi, hwd_lo, hwd_hi, h1, h2⟩
  refine ⟨?_, δ, ⟨hδ, hδ_lt⟩, scaleOf k nu * (d / 2) * b, by positivity,
    scaleOf k nu * (3 * d / 2) * b, by positivity, hmain⟩
  rw [tendsto_atTop]
  intro B
  set B' := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [Ioo_mem_nhdsLT (show D - min δ (1 / (2 * k * B')) < D by
    have hmp : 0 < min δ (1 / (2 * k * B')) := lt_min hδ (by positivity)
    linarith)] with s hs
  have hr : 0 < D - s := sub_pos.mpr hs.2
  have hmem : s ∈ Ico (D - δ) D := ⟨by linarith [hs.1, min_le_left δ (1 / (2 * k * B'))], hs.2⟩
  have h1 : D - s < 1 / (2 * k * B') := by linarith [hs.1, min_le_right δ (1 / (2 * k * B'))]
  have h2 : B' ≤ (2 * k * (D - s))⁻¹ := by
    rw [show (2 * k * (D - s))⁻¹ = 1 / (2 * k * (D - s)) by ring, le_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at h1; linarith
  exact (le_max_left B 1).trans (h2.trans (hmain s hmem).1)

/-! ### Small modular helpers for `scalar_polePart_exists` -/

private lemma log_dom_bound {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    r * (1 - Real.log r) ^ 2 ≤ 4 := by
  have hsq : 0 < r ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hr _
  have h1 := Real.log_le_sub_one_of_pos hsq
  rw [Real.log_rpow hr] at h1
  have h2 : 1 - Real.log r ≤ 2 * r ^ (-(1 / 2 : ℝ)) := by linarith
  have h3 := pow_le_pow_left₀ (by linarith [Real.log_nonpos hr.le hr1]) h2 2
  rw [mul_pow, ← Real.rpow_mul_natCast hr.le,
    show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hr.le
  field_simp [hr.ne'] at h4; linarith

private lemma pole_L_barrier {D s₀ A₁ A₂ : ℝ} {L L' : ℝ → ℝ}
    (hs₀ : s₀ < D) (hδ1 : D - s₀ ≤ 1 / 2) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hLd : ∀ t ∈ Ico s₀ D, HasDerivAt L (L' t) t)
    (hLbd : ∀ t ∈ Ico s₀ D, |L' t| ≤ A₁ * (D - t) ^ 2 * |L t| + A₂ * (1 - Real.log (D - t)) / (D - t)) :
    ∀ s ∈ Ico s₀ D,
      |L s| ≤ (|L s₀| + A₂ + 1) * Real.exp (A₁ * (D - s₀)) * (1 - Real.log (D - s)) ^ 2 := by
  intro s hs
  have hlog_neg : ∀ t ∈ Ico s₀ D, Real.log (D - t) < 0 := fun t ht =>
    Real.log_neg (sub_pos.mpr ht.2) (by linarith [ht.1, hδ1])
  have hε_le : ∀ ε > (0 : ℝ),
      Real.exp (-A₁ * (s - s₀)) * Real.sqrt ((L s) ^ 2 + ε ^ 2) - A₂ * (1 - Real.log (D - s)) ^ 2 ≤
      Real.sqrt ((L s₀) ^ 2 + ε ^ 2) - A₂ * (1 - Real.log (D - s₀)) ^ 2 := by
    intro ε hε
    let u : ℝ → ℝ := fun t => Real.sqrt ((L t) ^ 2 + ε ^ 2)
    let φ : ℝ → ℝ := fun t => Real.exp (-A₁ * (t - s₀)) * u t - A₂ * (1 - Real.log (D - t)) ^ 2
    have hφ_d : ∀ t ∈ Ico s₀ D, HasDerivAt φ
        (Real.exp (-A₁ * (t - s₀)) * (-A₁ * u t + L t * L' t / u t) -
          2 * A₂ * (1 - Real.log (D - t)) / (D - t)) t := fun t ht => by
      have hr : 0 < D - t := sub_pos.mpr ht.2
      have hup : 0 < u t := Real.sqrt_pos_of_pos (by positivity)
      have hud : HasDerivAt u (L t * L' t / u t) t :=
        ((Real.hasDerivAt_sqrt (by positivity : (L t) ^ 2 + ε ^ 2 ≠ 0)).comp t
          (((hLd t ht).pow 2).add_const (ε ^ 2))).congr_deriv (by
            simp only [u, Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hup.ne'])
      have hed : HasDerivAt (fun x => Real.exp (-A₁ * (x - s₀))) (-A₁ * Real.exp (-A₁ * (t - s₀))) t :=
        (((hasDerivAt_id' t).sub_const s₀).const_mul (-A₁)).exp.congr_deriv (by ring)
      have hld : HasDerivAt (fun x => A₂ * (1 - Real.log (D - x)) ^ 2)
          (2 * A₂ * (1 - Real.log (D - t)) / (D - t)) t := by
        have h1 : HasDerivAt (fun x => D - x) (-1) t := by simpa using (hasDerivAt_id' t).const_sub D
        have h2 : HasDerivAt (fun x => 1 - Real.log (D - x)) (1 / (D - t)) t :=
          ((h1.log hr.ne').const_sub 1).congr_deriv (by field_simp [hr.ne'])
        exact ((h2.pow 2).const_mul A₂).congr_deriv (by ring)
      exact ((hed.mul hud).sub hld).congr_deriv (by ring)
    have hanti : AntitoneOn φ (Icc s₀ s) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₀ s)
        (fun t ht => (hφ_d t ⟨ht.1, lt_of_le_of_lt ht.2 hs.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => (hφ_d t ⟨(interior_subset ht).1, lt_of_le_of_lt (interior_subset ht).2 hs.2⟩).hasDerivWithinAt)
        fun t ht => by
          have ht' : t ∈ Ico s₀ D := ⟨(interior_subset ht).1, lt_of_le_of_lt (interior_subset ht).2 hs.2⟩
          have hr : 0 < D - t := sub_pos.mpr ht'.2
          have hr1 : D - t ≤ 1 := by linarith [ht'.1, hδ1]
          have hup : 0 < u t := Real.sqrt_pos_of_pos (by positivity)
          have hLu : |L t| ≤ u t := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
          have h1 : L t * L' t / u t ≤ |L t| * |L' t| / u t := by
            have := le_abs_self (L t * L' t); rw [abs_mul] at this
            exact div_le_div_of_nonneg_right this hup.le
          have h2 : |L t| * |L' t| / u t ≤ A₁ * u t + A₂ * (1 - Real.log (D - t)) / (D - t) := by
            have hq : |L t| / u t ≤ 1 := (div_le_one hup).mpr hLu
            have hmul := mul_le_mul hq (hLbd t ht') (abs_nonneg _) zero_le_one
            have hr2 : (D - t) ^ 2 ≤ 1 := by nlinarith
            have hlu := mul_le_mul_of_nonneg_left hLu hA₁
            rw [mul_div_right_comm]
            nlinarith [mul_nonneg hA₁ (abs_nonneg (L t))]
          have he1 : Real.exp (-A₁ * (t - s₀)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [ht'.1])
          have hln : 0 ≤ 1 - Real.log (D - t) := by linarith [hlog_neg t ht']
          have hA2nn : 0 ≤ A₂ * (1 - Real.log (D - t)) / (D - t) := by positivity
          have hm1 := mul_le_mul_of_nonneg_left (show -A₁ * u t + L t * L' t / u t ≤
            A₂ * (1 - Real.log (D - t)) / (D - t) by linarith) (Real.exp_pos (-A₁ * (t - s₀))).le
          have hm2 := mul_le_of_le_one_left hA2nn he1
          have h2A : 2 * A₂ * (1 - Real.log (D - t)) / (D - t) = 2 * (A₂ * (1 - Real.log (D - t)) / (D - t)) := by ring
          linarith
    simpa [φ] using hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
  have hcs : Continuous (fun ε : ℝ => Real.sqrt ((L s) ^ 2 + ε ^ 2)) := by fun_prop
  have hcs₀ : Continuous (fun ε : ℝ => Real.sqrt ((L s₀) ^ 2 + ε ^ 2)) := by fun_prop
  have ht1 : Tendsto (fun ε : ℝ => Real.exp (-A₁ * (s - s₀)) * Real.sqrt ((L s) ^ 2 + ε ^ 2) -
      A₂ * (1 - Real.log (D - s)) ^ 2) (𝓝[>] 0)
      (𝓝 (Real.exp (-A₁ * (s - s₀)) * |L s| - A₂ * (1 - Real.log (D - s)) ^ 2)) := by
    have h0 : Tendsto (fun ε : ℝ => Real.sqrt ((L s) ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 |L s|) := by
      simpa [Real.sqrt_sq_eq_abs] using (hcs.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact (h0.const_mul (Real.exp (-A₁ * (s - s₀)))).sub_const (A₂ * (1 - Real.log (D - s)) ^ 2)
  have ht2 : Tendsto (fun ε : ℝ => Real.sqrt ((L s₀) ^ 2 + ε ^ 2) -
      A₂ * (1 - Real.log (D - s₀)) ^ 2) (𝓝[>] 0)
      (𝓝 (|L s₀| - A₂ * (1 - Real.log (D - s₀)) ^ 2)) := by
    have h0 : Tendsto (fun ε : ℝ => Real.sqrt ((L s₀) ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 |L s₀|) := by
      simpa [Real.sqrt_sq_eq_abs] using (hcs₀.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact h0.sub_const (A₂ * (1 - Real.log (D - s₀)) ^ 2)
  have hle := le_of_tendsto_of_tendsto ht1 ht2 (eventually_of_mem self_mem_nhdsWithin hε_le)
  have h1 := mul_le_mul_of_nonneg_left (show Real.exp (-A₁ * (s - s₀)) * |L s| ≤
    |L s₀| + A₂ * (1 - Real.log (D - s)) ^ 2 by nlinarith [sq_nonneg (1 - Real.log (D - s₀))])
    (Real.exp_pos (A₁ * (s - s₀))).le
  rw [← mul_assoc, ← Real.exp_add, show A₁ * (s - s₀) + -A₁ * (s - s₀) = 0 by ring,
    Real.exp_zero, one_mul] at h1
  have hln2 : 1 ≤ (1 - Real.log (D - s)) ^ 2 := by nlinarith [hlog_neg s hs]
  have hA1e : Real.exp (A₁ * (s - s₀)) ≤ Real.exp (A₁ * (D - s₀)) :=
    Real.exp_le_exp.mpr (by nlinarith [hs.2])
  have hmid : Real.exp (A₁ * (s - s₀)) * (|L s₀| + A₂ * (1 - Real.log (D - s)) ^ 2) ≤
      Real.exp (A₁ * (D - s₀)) * ((|L s₀| + A₂ + 1) * (1 - Real.log (D - s)) ^ 2) :=
    mul_le_mul hA1e (by nlinarith [abs_nonneg (L s₀)]) (by positivity) (Real.exp_pos _).le
  exact h1.trans (hmid.trans_eq (by ring))

private lemma pole_r_rem_bd {k nu c mixed aPsi pval χ D m₁ m₂ s : ℝ}
    (hk : 0 < k) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs_lt : s < D) (hr1 : D - s ≤ 1 / 2)
    (hw_pos : 0 < wFun k nu s) (hw_hi : wFun k nu s ≤ 2 / (k * (D - s)))
    (hy_lo : m₁ * (D - s) ≤ scaleOf k nu * yFun k nu s)
    (hy_hi : scaleOf k nu * yFun k nu s ≤ m₂ * (D - s)) :
    let Cy := |Real.log m₁| + |Real.log m₂|
    let Crem := 2 * (|D| + 1) * |mixed| / k + |aPsi| / k * (Cy + 1) + |pval| + |χ| + 1
    |rFun k nu c mixed aPsi pval χ s - c * wFun k nu s ^ 3| ≤
      Crem * (1 - Real.log (D - s)) / (D - s) := by
  intro Cy Crem
  set r := D - s
  have hr : 0 < r := sub_pos.mpr hs_lt
  have hr_le1 : r ≤ 1 := by linarith
  have hln_neg : Real.log r < 0 := Real.log_neg hr (by linarith)
  have hln : 1 ≤ 1 - Real.log r := by linarith
  have hs_abs : |s| ≤ |D| + 1 := by
    have := abs_sub D r; rw [show D - r = s by simp [r], abs_of_pos hr] at this; linarith
  have hlogY : |logYFun k nu s| ≤ Cy - Real.log r := by
    have hl1 := Real.log_le_log (mul_pos hm₁ hr) hy_lo
    have hl2 := Real.log_le_log (lt_of_lt_of_le (mul_pos hm₁ hr) hy_lo) hy_hi
    rw [Real.log_mul hm₁.ne' hr.ne'] at hl1; rw [Real.log_mul hm₂.ne' hr.ne'] at hl2
    unfold logYFun; rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log m₁), abs_nonneg (Real.log m₂)],
      by linarith [le_abs_self (Real.log m₂), abs_nonneg (Real.log m₁)]⟩
  have hsw : |s * wFun k nu s * mixed| ≤ (2 * (|D| + 1) * |mixed| / k) * (1 - Real.log r) / r := by
    rw [abs_mul, abs_mul, abs_of_pos hw_pos]
    have h1 : |s| * wFun k nu s * |mixed| ≤ (2 * (|D| + 1) * |mixed| / k) / r :=
      (mul_le_mul_of_nonneg_right (mul_le_mul hs_abs hw_hi hw_pos.le (by positivity))
        (abs_nonneg _)).trans_eq (by ring)
    exact h1.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hln) hr.le)
  have hla : |pval - logYFun k nu s / k * aPsi + χ| ≤
      (|aPsi| / k * (Cy + 1) + |pval| + |χ|) * (1 - Real.log r) / r := by
    have h1 := abs_add_le (pval - logYFun k nu s / k * aPsi) χ
    have h2 := abs_sub pval (logYFun k nu s / k * aPsi)
    rw [abs_mul, abs_div, abs_of_pos hk] at h2
    have hlog_step : |logYFun k nu s| / k * |aPsi| ≤ |aPsi| / k * (Cy + 1) * (1 - Real.log r) := by
      have hCy_nn : 0 ≤ Cy := by positivity
      have hcl : Cy - Real.log r ≤ (Cy + 1) * (1 - Real.log r) := by nlinarith
      calc |logYFun k nu s| / k * |aPsi|
          = |aPsi| / k * |logYFun k nu s| := by ring
        _ ≤ |aPsi| / k * (Cy - Real.log r) := mul_le_mul_of_nonneg_left hlogY (by positivity)
        _ ≤ |aPsi| / k * ((Cy + 1) * (1 - Real.log r)) := mul_le_mul_of_nonneg_left hcl (by positivity)
        _ = |aPsi| / k * (Cy + 1) * (1 - Real.log r) := by ring
    have hp_step : |pval| ≤ |pval| * (1 - Real.log r) := le_mul_of_one_le_right (abs_nonneg _) hln
    have hc_step : |χ| ≤ |χ| * (1 - Real.log r) := le_mul_of_one_le_right (abs_nonneg _) hln
    have hb1 : |pval - logYFun k nu s / k * aPsi + χ| ≤
        (|aPsi| / k * (Cy + 1) + |pval| + |χ|) * (1 - Real.log r) := by linarith
    exact hb1.trans ((le_div_iff₀ hr).mpr (mul_le_of_le_one_right (by positivity) hr_le1))
  unfold rFun
  rw [show c * wFun k nu s ^ 3 + s * wFun k nu s * mixed + (pval - logYFun k nu s / k * aPsi) + χ -
    c * wFun k nu s ^ 3 = s * wFun k nu s * mixed + (pval - logYFun k nu s / k * aPsi + χ) by ring]
  have ht := abs_add_le (s * wFun k nu s * mixed) (pval - logYFun k nu s / k * aPsi + χ)
  have hsum : (2 * (|D| + 1) * |mixed| / k) * (1 - Real.log r) / r +
      (|aPsi| / k * (Cy + 1) + |pval| + |χ|) * (1 - Real.log r) / r ≤ Crem * (1 - Real.log r) / r := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by simp only [Crem]; nlinarith [hln]) hr.le
  linarith

private lemma pole_H'_pointwise_bd {k nu c D BL Crem Ls Ws Wds Rem s : ℝ}
    (hk : 0 < k) (hnu : 0 < nu) (hBL : 0 ≤ BL) (hCrem : 0 ≤ Crem)
    (hs_lt : s < D) (hr1 : D - s ≤ 1 / 2)
    (hw_pos : 0 < Ws) (hw_hi : Ws ≤ 2 / (k * (D - s)))
    (hwd_pos : 0 < Wds) (hwd_eq : Wds = k * Ws ^ 2 + nu * s)
    (hinv_w : Ws⁻¹ ≤ 2 * k * (D - s))
    (hinv_wd : Wds⁻¹ ≤ 4 * k * (D - s) ^ 2)
    (hL_bd : |Ls| ≤ BL * (1 - Real.log (D - s)) ^ 2)
    (hRem_bd : |Rem| ≤ Crem * (1 - Real.log (D - s)) / (D - s)) :
    let C3 := 64 * k * nu * (|D| + 1) + 8 * k ^ 2 * nu ^ 2 * (|D| + 1) ^ 2
    |-(nu * Ls + (c * Ws ^ 3 + Rem)) / Wds + c / k ^ 2 * (Wds / Ws)| ≤
      16 * k * nu * BL + 16 * k * Crem + |c| / k ^ 2 * C3 + 1 := by
  intro C3
  set r := D - s
  have hr : 0 < r := sub_pos.mpr hs_lt
  have hr_le1 : r ≤ 1 := by linarith
  have hld : r * (1 - Real.log r) ^ 2 ≤ 4 := log_dom_bound hr hr_le1
  have hln1 : 1 ≤ 1 - Real.log r := by linarith [Real.log_neg hr (by linarith)]
  have hs_abs : |s| ≤ |D| + 1 := by
    have := abs_sub D r; rw [show D - r = s by simp [r], abs_of_pos hr] at this; linarith
  have hsplit : -(nu * Ls + (c * Ws ^ 3 + Rem)) / Wds + c / k ^ 2 * (Wds / Ws) =
      -(nu * Ls) / Wds - Rem / Wds +
        c / k ^ 2 * ((2 * k * nu * s * Ws ^ 2 + nu ^ 2 * s ^ 2) / (Ws * Wds)) := by
    have h1 : Wds ^ 2 - k ^ 2 * Ws ^ 4 = 2 * k * nu * s * Ws ^ 2 + nu ^ 2 * s ^ 2 := by
      rw [hwd_eq]; ring
    rw [← h1]; field_simp [hk.ne', hw_pos.ne', hwd_pos.ne']; ring
  rw [hsplit]
  have ht1 : |-(nu * Ls) / Wds| ≤ 16 * k * nu * BL := by
    rw [abs_div, abs_neg, abs_mul, abs_of_pos hnu, abs_of_pos hwd_pos, div_eq_mul_inv]
    have h1 : nu * |Ls| * Wds⁻¹ ≤ 4 * k * nu * BL * (r * (r * (1 - Real.log r) ^ 2)) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hL_bd hnu.le) hinv_wd
        (inv_nonneg.mpr hwd_pos.le) (by positivity)).trans_eq (by ring)
    have h2 : r * (r * (1 - Real.log r) ^ 2) ≤ 4 :=
      (mul_le_of_le_one_left (mul_nonneg hr.le (sq_nonneg _)) hr_le1).trans hld
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  have ht2 : |Rem / Wds| ≤ 16 * k * Crem := by
    rw [abs_div, abs_of_pos hwd_pos, div_eq_mul_inv]
    have h1 : |Rem| * Wds⁻¹ ≤ 4 * k * Crem * (r * (1 - Real.log r)) :=
      (mul_le_mul hRem_bd hinv_wd (inv_nonneg.mpr hwd_pos.le) (by positivity)).trans_eq
        (by field_simp [hr.ne'])
    have h2 : r * (1 - Real.log r) ≤ 4 :=
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hln1 (by norm_num : 2 ≠ 0)) hr.le).trans hld
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  have ht3 : |c / k ^ 2 * ((2 * k * nu * s * Ws ^ 2 + nu ^ 2 * s ^ 2) / (Ws * Wds))| ≤
      |c| / k ^ 2 * C3 := by
    rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hk)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_div, abs_of_pos (mul_pos hw_pos hwd_pos), div_eq_mul_inv]
    have hnum : |2 * k * nu * s * Ws ^ 2 + nu ^ 2 * s ^ 2| ≤
        (8 * nu * (|D| + 1) / k + nu ^ 2 * (|D| + 1) ^ 2) / r ^ 2 := by
      have htri := abs_add_le (2 * k * nu * s * Ws ^ 2) (nu ^ 2 * s ^ 2)
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * k * nu), abs_pow, abs_of_pos hw_pos,
        abs_mul, abs_of_pos (sq_pos_of_pos hnu), abs_pow] at htri
      have h1 : 2 * k * nu * |s| * Ws ^ 2 ≤ 8 * nu * (|D| + 1) / k / r ^ 2 :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hs_abs (by positivity))
          (pow_le_pow_left₀ hw_pos.le hw_hi 2) (sq_nonneg _) (by positivity)).trans_eq
          (by field_simp [hk.ne', hr.ne']; ring)
      have h2 : nu ^ 2 * |s| ^ 2 ≤ nu ^ 2 * (|D| + 1) ^ 2 / r ^ 2 := by
        have hs2 : |s| ^ 2 ≤ (|D| + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
        have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr, hr_le1]
        exact (mul_le_mul_of_nonneg_left hs2 (sq_nonneg nu)).trans
          ((le_div_iff₀ (sq_pos_of_pos hr)).mpr (mul_le_of_le_one_right (by positivity) hr2))
      rw [add_div]; linarith
    have hdi : (Ws * Wds)⁻¹ ≤ 8 * k ^ 2 * r ^ 3 := by
      rw [mul_inv]; exact (mul_le_mul hinv_w hinv_wd (inv_nonneg.mpr hwd_pos.le) (by positivity)).trans_eq (by ring)
    have heq : (8 * nu * (|D| + 1) / k + nu ^ 2 * (|D| + 1) ^ 2) / r ^ 2 * (8 * k ^ 2 * r ^ 3) = C3 * r := by
      simp only [C3]; field_simp [hk.ne', hr.ne']; ring
    exact (mul_le_mul hnum hdi (inv_nonneg.mpr (mul_pos hw_pos hwd_pos).le) (by positivity)).trans
      (by rw [heq]; exact mul_le_of_le_one_right (by positivity) hr_le1)
  have htr1 := abs_add_le (-(nu * Ls) / Wds - Rem / Wds)
    (c / k ^ 2 * ((2 * k * nu * s * Ws ^ 2 + nu ^ 2 * s ^ 2) / (Ws * Wds)))
  have htr2 := abs_sub (-(nu * Ls) / Wds) (Rem / Wds)
  linarith

/-- Existence and uniqueness of `C_A` via direct `s`-variable differentiation. -/
theorem scalar_polePart_exists {k nu c mixed aPsi pval χ : ℝ} (hk : 0 < k) (hnu : 0 < nu) :
    let D := delayOf k nu
    let z := zFun k nu c mixed aPsi pval χ
    let w := wFun k nu
    ∃! C : ℝ, Tendsto (fun s => -z s / deriv w s + c / k ^ 2 * Real.log (w s)) (𝓝[<] D) (𝓝 C) := by
  intro D z w
  obtain ⟨_, δ, ⟨hδ, hδ_lt⟩, m₁, hm₁, m₂, hm₂, hpb⟩ := wFun_pole_bounds hk hnu
  set s₀ := D - δ
  have hs₀ : s₀ < D := by linarith
  have hδ1 : D - s₀ ≤ 1 / 2 := by linarith
  let L : ℝ → ℝ := fun s => -z s / deriv w s
  let H : ℝ → ℝ := fun s => L s + c / k ^ 2 * Real.log (w s)
  let H' : ℝ → ℝ := fun s => -(nu * L s + rFun k nu c mixed aPsi pval χ s) / deriv w s +
    c / k ^ 2 * (deriv w s / w s)
  have hL_d : ∀ s ∈ Ico s₀ D, HasDerivAt L (-(nu * L s + rFun k nu c mixed aPsi pval χ s) / deriv w s) s := by
    intro s hs; have hr : 0 < D - s := sub_pos.mpr hs.2
    have hwdp : 0 < deriv w s := lt_of_lt_of_le (by positivity) (hpb s hs).2.2.1
    have hwd_ne : deriv w s ≠ 0 := hwdp.ne'
    have h := (hasDerivAt_zFun (c := c) (mixed := mixed) (aPsi := aPsi) (pval := pval) (χ := χ)
      hk hnu hs.2).neg.div (hasDerivAt_wFun_deriv hk hnu hs.2) hwd_ne
    refine h.congr_deriv ?_
    change (-(2 * k * w s * z s + rFun k nu c mixed aPsi pval χ s) * deriv w s -
        -z s * (2 * k * w s * deriv w s + nu)) / deriv w s ^ 2 =
      -(nu * (-z s / deriv w s) + rFun k nu c mixed aPsi pval χ s) / deriv w s
    field_simp [hwd_ne]; ring
  have hH_d : ∀ s ∈ Ico s₀ D, HasDerivAt H (H' s) s := fun s hs => by
    have hr : 0 < D - s := sub_pos.mpr hs.2
    have hwp : 0 < w s := lt_of_lt_of_le (by positivity) (hpb s hs).1
    have hw_d := hasDerivAt_wFun hk hnu hs.2
    exact (hL_d s hs).add (((hw_d.log hwp.ne').const_mul (c / k ^ 2)).congr_deriv (by rw [hw_d.deriv]))
  let Cy := |Real.log m₁| + |Real.log m₂|
  let Crem := 2 * (|D| + 1) * |mixed| / k + |aPsi| / k * (Cy + 1) + |pval| + |χ| + 1
  have hrem : ∀ s ∈ Ico s₀ D,
      |rFun k nu c mixed aPsi pval χ s - c * w s ^ 3| ≤ Crem * (1 - Real.log (D - s)) / (D - s) :=
    fun s hs => by
      have hr : 0 < D - s := sub_pos.mpr hs.2
      exact pole_r_rem_bd hk hm₁ hm₂ hs.2 (by linarith [hs.1, hδ_lt])
        (lt_of_lt_of_le (by positivity) (hpb s hs).1) (hpb s hs).2.1
        (hpb s hs).2.2.2.2.1 (hpb s hs).2.2.2.2.2
  let A₁ := 4 * k * nu
  let A₂ := 4 * k * (8 * |c| / k ^ 3 + Crem)
  have hL'_bd : ∀ s ∈ Ico s₀ D,
      |-(nu * L s + rFun k nu c mixed aPsi pval χ s) / deriv w s| ≤
        A₁ * (D - s) ^ 2 * |L s| + A₂ * (1 - Real.log (D - s)) / (D - s) := by
    intro s hs
    have hr : 0 < D - s := sub_pos.mpr hs.2
    have hr1 : D - s ≤ 1 := by linarith [hs.1, hδ_lt]
    have hln : 1 ≤ 1 - Real.log (D - s) := by linarith [Real.log_neg hr (by linarith [hs.1, hδ_lt])]
    have hwp : 0 < w s := lt_of_lt_of_le (by positivity) (hpb s hs).1
    have hwdp : 0 < deriv w s := lt_of_lt_of_le (by positivity) (hpb s hs).2.2.1
    have hinv : (deriv w s)⁻¹ ≤ 4 * k * (D - s) ^ 2 := by
      have := inv_anti₀ (by positivity) (hpb s hs).2.2.1; rwa [inv_inv] at this
    have hw3 : |c * w s ^ 3| ≤ 8 * |c| / k ^ 3 * (1 - Real.log (D - s)) / (D - s) ^ 3 := by
      rw [abs_mul, abs_pow, abs_of_pos hwp]
      have h1 : |c| * w s ^ 3 ≤ 8 * |c| / k ^ 3 / (D - s) ^ 3 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hwp.le (hpb s hs).2.1 3) (abs_nonneg _)).trans_eq
          (by dsimp only [D] at *; field_simp [hk.ne', hr.ne']; ring)
      exact h1.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hln) (pow_nonneg hr.le 3))
    have hre : Crem * (1 - Real.log (D - s)) / (D - s) ≤ Crem * (1 - Real.log (D - s)) / (D - s) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hr 3) (by nlinarith)
    have hR : |rFun k nu c mixed aPsi pval χ s| ≤
        (8 * |c| / k ^ 3 + Crem) * (1 - Real.log (D - s)) / (D - s) ^ 3 := by
      have ht := abs_add_le (c * w s ^ 3) (rFun k nu c mixed aPsi pval χ s - c * w s ^ 3)
      rw [show c * w s ^ 3 + (rFun k nu c mixed aPsi pval χ s - c * w s ^ 3) =
        rFun k nu c mixed aPsi pval χ s by ring] at ht
      have hadd : 8 * |c| / k ^ 3 * (1 - Real.log (D - s)) / (D - s) ^ 3 +
          Crem * (1 - Real.log (D - s)) / (D - s) ^ 3 =
          (8 * |c| / k ^ 3 + Crem) * (1 - Real.log (D - s)) / (D - s) ^ 3 := by ring
      linarith [hrem s hs]
    rw [abs_div, abs_neg, abs_of_pos hwdp, div_eq_mul_inv]
    have htri := abs_add_le (nu * L s) (rFun k nu c mixed aPsi pval χ s)
    rw [abs_mul, abs_of_pos hnu] at htri
    exact (mul_le_mul (htri.trans (add_le_add_right hR _)) hinv (inv_nonneg.mpr hwdp.le)
      (by positivity)).trans_eq (by dsimp only [A₁, A₂]; field_simp [hr.ne'])
  have hL_bd : ∀ s ∈ Ico s₀ D, |L s| ≤
      (|L s₀| + A₂ + 1) * Real.exp (A₁ * (D - s₀)) * (1 - Real.log (D - s)) ^ 2 :=
    pole_L_barrier hs₀ hδ1 (by positivity) (by positivity) hL_d hL'_bd
  let BL := (|L s₀| + A₂ + 1) * Real.exp (A₁ * (D - s₀))
  let C3 := 64 * k * nu * (|D| + 1) + 8 * k ^ 2 * nu ^ 2 * (|D| + 1) ^ 2
  let CH := 16 * k * nu * BL + 16 * k * Crem + |c| / k ^ 2 * C3 + 1
  have hCH : 0 < CH := by positivity
  have hH'_le : ∀ s ∈ Ico s₀ D, |H' s| ≤ CH := fun s hs => by
    have hr : 0 < D - s := sub_pos.mpr hs.2
    have hinv_wd : (deriv w s)⁻¹ ≤ 4 * k * (D - s) ^ 2 := by
      have := inv_anti₀ (by positivity) (hpb s hs).2.2.1; rwa [inv_inv] at this
    have hinv_w : (w s)⁻¹ ≤ 2 * k * (D - s) := by
      have := inv_anti₀ (by positivity) (hpb s hs).1; rwa [inv_inv] at this
    have hRem_eq : rFun k nu c mixed aPsi pval χ s =
        c * w s ^ 3 + (rFun k nu c mixed aPsi pval χ s - c * w s ^ 3) := by ring
    dsimp only [H']
    rw [hRem_eq]
    exact pole_H'_pointwise_bd hk hnu (by positivity) (by positivity) hs.2 (by linarith [hs.1, hδ_lt])
      (lt_of_lt_of_le (by positivity) (hpb s hs).1) (hpb s hs).2.1
      (lt_of_lt_of_le (by positivity) (hpb s hs).2.2.1) (hasDerivAt_wFun hk hnu hs.2).deriv
      hinv_w hinv_wd (hL_bd s hs) (hrem s hs)
  have hH'_cont : ContinuousOn H' (Ico s₀ D) := fun s hs => by
    have hr : 0 < D - s := sub_pos.mpr hs.2
    have hwp : 0 < w s := lt_of_lt_of_le (by positivity) (hpb s hs).1
    have hwdp : 0 < deriv w s := lt_of_lt_of_le (by positivity) (hpb s hs).2.2.1
    have hLc := (hL_d s hs).continuousAt
    have hwc := (hasDerivAt_wFun hk hnu hs.2).continuousAt
    have hwdc := (hasDerivAt_wFun_deriv hk hnu hs.2).continuousAt
    have hlc := (hasDerivAt_logYFun hk hnu hs.2).continuousAt
    have hRc : ContinuousAt (rFun k nu c mixed aPsi pval χ) s := by
      unfold rFun
      exact (((continuousAt_const.mul (hwc.pow 3)).add
        ((continuousAt_id.mul hwc).mul continuousAt_const)).add
        (continuousAt_const.sub ((hlc.div_const k).mul continuousAt_const))).add continuousAt_const
    exact ((((hLc.const_mul nu).add hRc).neg.div hwdc hwdp.ne').add
      (continuousAt_const.mul (hwdc.div hwc hwp.ne'))).continuousWithinAt
  have hH'_int : IntegrableOn H' (Ioo s₀ D) :=
    (integrableOn_const (C := CH) (hs := measure_Ioo_lt_top.ne)).mono'
      ((hH'_cont.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
        rw [Real.norm_eq_abs]; exact hH'_le s (Ioo_subset_Ico_self hs))
  have hlim_H : Tendsto H (𝓝[<] D) (𝓝 (H s₀ + ∫ t in Ioo s₀ D, H' t)) := by
    have hftc : ∀ s ∈ Ioo s₀ D, H s = H s₀ + ∫ t in Ioo s₀ s, H' t := fun s hs => by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => by
          rw [uIcc_of_le hs.1.le] at ht
          exact hH_d t ⟨ht.1, lt_of_le_of_lt ht.2 hs.2⟩)
        ((hH'_cont.mono (fun t (ht : t ∈ Icc s₀ s) => ⟨ht.1, lt_of_le_of_lt ht.2 hs.2⟩)).intervalIntegrable_of_Icc hs.1.le)
      rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo] at h; linarith
    have hlim : Tendsto (fun s => ∫ t in Ioo s₀ s, H' t) (𝓝[<] D) (𝓝 (∫ t in Ioo s₀ D, H' t)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min δ (ε / CH), by positivity, fun s hs hdist => ?_⟩
      have hds : D - s < min δ (ε / CH) := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs)] at hdist; linarith
      have hs_gt : s₀ < s := by linarith [hds.trans_le (min_le_left _ _)]
      have hdiff : (∫ t in Ioo s₀ D, H' t) - (∫ t in Ioo s₀ s, H' t) = ∫ t in Ioo s D, H' t := by
        have hu : Ioo s₀ s ∪ Ico s D = Ioo s₀ D := by
          ext t; simp only [mem_union, mem_Ioo, mem_Ico]
          exact ⟨fun h => h.elim (fun ⟨a, b⟩ => ⟨a, b.trans hs⟩) (fun ⟨a, b⟩ => ⟨hs_gt.trans_le a, b⟩),
            fun ⟨a, b⟩ => (lt_or_ge t s).imp (fun h => ⟨a, h⟩) (fun h => ⟨h, b⟩)⟩
        have h1 : IntegrableOn H' (Ioo s₀ s) := hH'_int.mono_set (Ioo_subset_Ioo le_rfl hs.le)
        have h2 : IntegrableOn H' (Ico s D) := hH'_int.mono_set fun t ht => ⟨hs_gt.trans_le ht.1, ht.2⟩
        rw [← hu, setIntegral_union (disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1])
          measurableSet_Ico h1 h2, integral_Ico_eq_integral_Ioo]
        ring
      rw [Real.dist_eq, show (∫ t in Ioo s₀ s, H' t) - (∫ t in Ioo s₀ D, H' t) =
        -(∫ t in Ioo s D, H' t) by linarith, abs_neg]
      have hbd : |∫ t in Ioo s D, H' t| ≤ CH * (D - s) := by
        calc |∫ t in Ioo s D, H' t| ≤ ∫ t in Ioo s D, ‖H' t‖ := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm H'
          _ ≤ ∫ _ in Ioo s D, CH := setIntegral_mono_on
              (hH'_int.mono_set (Ioo_subset_Ioo hs_gt.le le_rfl)).norm
              (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
              fun t ht => by rw [Real.norm_eq_abs]; exact hH'_le t ⟨hs_gt.le.trans ht.1.le, ht.2⟩
          _ = CH * (D - s) := by simp [mul_comm, max_eq_left (sub_nonneg.mpr hs.le)]
      exact lt_of_le_of_lt hbd ((lt_div_iff₀' hCH).mp (hds.trans_le (min_le_right _ _)))
    exact (hlim.const_add (H s₀)).congr' (eventually_of_mem (Ioo_mem_nhdsLT hs₀) fun s hs => (hftc s hs).symm)
  exact ⟨H s₀ + ∫ t in Ioo s₀ D, H' t, hlim_H, fun C' hC' => tendsto_nhds_unique hC' hlim_H⟩

/-! ### Bridge to `FoldExit.polePart` -/

theorem airyIntegrand_eq_scalar (p : Model) (n : ℕ) (g : Chart) (r : Contact)
    (pStar : X) (χ s : ℝ) :
    airyIntegrand p n g r standardAiry pStar χ s =
      scalarIntegrand (κ p n g r) (ν p n g r) (cubic p n g r)
        (deriv (fun a => fderiv ℝ (speed p n g a) r.v r.V) (critical g r))
        (Av p n g r (psi p n g r)) (Av p n g r pStar) χ s := by
  unfold airyIntegrand scalarIntegrand rFun yA W scaleAi yFun wFun logYFun scaleOf betaOf Av
  dsimp only
  rw [map_sub, map_smul, smul_eq_mul]
  rfl

theorem polePart_exists {p : Model} {n : ℕ} {g : Chart} {r : Contact}
    {pStar : X} {χ : ℝ}
    (hk : 0 < κ p n g r) (hnu : 0 < ν p n g r)
    (hχ : innerSource p n g r χ) :
    ∃ C : ℝ, polePart p n g r standardAiry pStar C := by
  obtain ⟨hw_top, δ, ⟨hδ, _⟩, _, _, _, _, hpb⟩ := wFun_pole_bounds hk hnu
  obtain ⟨C, hlim, _⟩ := scalar_polePart_exists
    (mixed := deriv (fun a => fderiv ℝ (speed p n g a) r.v r.V) (critical g r))
    (aPsi := Av p n g r (psi p n g r)) (pval := Av p n g r pStar) (χ := χ)
    (c := cubic p n g r) hk hnu
  refine ⟨C, χ, hχ, ?_, hw_top, ?_, ?_⟩
  · intro s hs
    exact (scalarIntegrand_integrableOn_Iic hk hnu hs).congr_fun
      (fun t _ => (airyIntegrand_eq_scalar p n g r pStar χ t).symm) measurableSet_Iic
  · filter_upwards [Ioo_mem_nhdsLT (show delayOf (κ p n g r) (ν p n g r) - δ <
      delayOf (κ p n g r) (ν p n g r) by linarith)] with s hs
    have hr : 0 < delayOf (κ p n g r) (ν p n g r) - s := sub_pos.mpr hs.2
    exact lt_of_lt_of_le (by positivity) (hpb s ⟨hs.1.le, hs.2⟩).2.2.1
  · have hW_eq : W p n g r standardAiry = wFun (κ p n g r) (ν p n g r) := by
      funext s; simp only [W, yA, wFun, yFun, betaOf, β]
    have hy_eq : yA p n g r standardAiry = yFun (κ p n g r) (ν p n g r) := by
      funext s; simp only [yA, yFun, betaOf, β]
    exact hlim.congr fun s => by
      rw [hW_eq, hy_eq]
      dsimp only [zFun, wFun, yFun, betaOf, airyIntegrand_eq_scalar]
      simp only [airyIntegrand_eq_scalar]

theorem polePart_unique_of_χ {p : Model} {n : ℕ} {g : Chart} {r : Contact}
    {A : Airy} {pStar : X} {C₁ C₂ χ : ℝ}
    (h1 : let f := airyIntegrand p n g r A pStar χ; let w := W p n g r A; let D := delay p n g r A
          let Z := fun s => (∫ t in Iic s, f t) / (yA p n g r A s) ^ 2
          Tendsto (fun s => -Z s / deriv w s + cubic p n g r / (κ p n g r) ^ 2 * Real.log (w s))
            (𝓝[<] D) (𝓝 C₁))
    (h2 : let f := airyIntegrand p n g r A pStar χ; let w := W p n g r A; let D := delay p n g r A
          let Z := fun s => (∫ t in Iic s, f t) / (yA p n g r A s) ^ 2
          Tendsto (fun s => -Z s / deriv w s + cubic p n g r / (κ p n g r) ^ 2 * Real.log (w s))
            (𝓝[<] D) (𝓝 C₂)) :
    C₁ = C₂ :=
  tendsto_nhds_unique h1 h2

end FoldExit.AiryPole