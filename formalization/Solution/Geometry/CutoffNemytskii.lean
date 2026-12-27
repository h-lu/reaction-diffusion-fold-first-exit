module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.Bridge
public import Solution.Geometry.ScaleComb
public import Mathlib.Analysis.Calculus.MeanValue
import all Solution.Spectral.Bridge

@[expose] public section

/-! # Admissible Derivatives & Cutoff Nonlinearity

Prepares `cutoffNonlin p R n (u, v) = χ(‖u‖²/R²) • P_n(u² + H(u,v,0))`
for the Vanderbauwhede–van Gils Banach-scale invariant-graph construction:
- Admissible derivative identities at `(0, 0, 0)` (`H, H_u, H_v, H_{uu} = 0`)
- `r0Slice p (u, v) = u² + H(u, v, 0)` and `exists_regular_ball`
- `rawNonlin`, `cutoffNonlin`, `rawNonlin_eq_recon`, `scaleSmoothOn_rawNonlin`
- `exists_cutoff_radius`: uniform `ScaleSmoothOn 5`, `‖D_u cutoffNonlin‖ ≤ C₁ * R`,
  and exact agreement with `F p n 0 u v + proj n v` on `‖u‖ ≤ R, ‖v‖ < R`
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff

namespace FoldExit.Geometry

open FoldExit.Spectral

/-! ### 1. Admissible reaction derivatives at `(0, 0, 0)` -/

theorem admissible_H_zero {p : Model} (ha : admissible p) : p.H (0, 0, 0) = 0 := by
  obtain ⟨_, _, C, _, hev⟩ := ha
  have hbd := hev.self_of_nhds.2 le_rfl
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at hbd
  exact abs_nonpos_iff.mp hbd

theorem admissible_d1_H_zero {p : Model} (ha : admissible p) :
    fderiv ℝ p.H (0, 0, 0) (1, 0, 0) = 0 := by
  obtain ⟨_, _, C, hC, hev⟩ := ha
  have hH_cd : ContDiffAt ℝ ∞ p.H (0, 0, 0) := hev.self_of_nhds.1.1
  have hd : HasDerivAt (fun t : ℝ => p.H (t, 0, 0)) (fderiv ℝ p.H (0, 0, 0) (1, 0, 0)) 0 :=
    (hH_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id 0).prodMk ((hasDerivAt_const 0 0).prodMk (hasDerivAt_const 0 0)))
  have hH0 : p.H (0, 0, 0) = 0 := by
    have hbd := hev.self_of_nhds.2 le_rfl
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at hbd
    exact abs_nonpos_iff.mp hbd
  have hcont : ContinuousAt (fun t : ℝ => (t, (0 : ℝ), (0 : ℝ))) 0 :=
    (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousAt
  have hev_t : ∀ᶠ t : ℝ in 𝓝 0, |p.H (t, 0, 0)| ≤ C * |t| ^ 3 := by
    filter_upwards [hcont.eventually hev] with t ht
    simpa using ht.2 le_rfl
  by_contra hne
  set L := |fderiv ℝ p.H (0, 0, 0) (1, 0, 0)|
  have hL_pos : 0 < L := abs_pos.mpr hne
  have hlo : ∀ᶠ t : ℝ in 𝓝[≠] 0, |p.H (t, 0, 0) / t - fderiv ℝ p.H (0, 0, 0) (1, 0, 0)| < L / 2 := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope_zero.mp hd).eventually
      (Metric.ball_mem_nhds _ (half_pos hL_pos))] with t ht
    simpa [hH0, Real.dist_eq, smul_eq_mul, div_eq_inv_mul] using ht
  have hhi : ∀ᶠ t : ℝ in 𝓝[≠] 0, C * |t| ^ 2 < L / 2 :=
    nhdsWithin_le_nhds <| (show Tendsto (fun t : ℝ => C * |t| ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) by
      simpa using (tendsto_const_nhds (x := C)).mul (((continuous_abs (G := ℝ)).pow 2).tendsto 0)).eventually
      (gt_mem_nhds (half_pos hL_pos))
  obtain ⟨t, ⟨⟨ht_ne, ht_bd⟩, ht_lo⟩, ht_hi⟩ :=
    ((eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds hev_t)).and hlo).and hhi |>.exists
  have hdiv : |p.H (t, 0, 0) / t| ≤ C * |t| ^ 2 := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr ht_ne)]
    calc |p.H (t, 0, 0)| ≤ C * |t| ^ 3 := ht_bd
      _ = C * |t| ^ 2 * |t| := by ring
  have htri : L ≤ |p.H (t, 0, 0) / t| + |p.H (t, 0, 0) / t - fderiv ℝ p.H (0, 0, 0) (1, 0, 0)| := by
    have := abs_sub_le (fderiv ℝ p.H (0, 0, 0) (1, 0, 0)) (p.H (t, 0, 0) / t) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at this; linarith
  linarith

theorem admissible_d2_H_zero {p : Model} (ha : admissible p) :
    fderiv ℝ p.H (0, 0, 0) (0, 1, 0) = 0 := by
  obtain ⟨_, _, C, hC, hev⟩ := ha
  have hH_cd : ContDiffAt ℝ ∞ p.H (0, 0, 0) := hev.self_of_nhds.1.1
  have hd : HasDerivAt (fun t : ℝ => p.H (0, t, 0)) (fderiv ℝ p.H (0, 0, 0) (0, 1, 0)) 0 :=
    (hH_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 0).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)))
  have hH0 : p.H (0, 0, 0) = 0 := by
    have hbd := hev.self_of_nhds.2 le_rfl
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at hbd
    exact abs_nonpos_iff.mp hbd
  have hcont : ContinuousAt (fun t : ℝ => ((0 : ℝ), t, (0 : ℝ))) 0 :=
    (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
  have hev_t : ∀ᶠ t : ℝ in 𝓝 0, |p.H (0, t, 0)| ≤ C * |t| ^ 2 := by
    filter_upwards [hcont.eventually hev] with t ht
    simpa [sq_abs] using ht.2 le_rfl
  by_contra hne
  set L := |fderiv ℝ p.H (0, 0, 0) (0, 1, 0)|
  have hL_pos : 0 < L := abs_pos.mpr hne
  have hlo : ∀ᶠ t : ℝ in 𝓝[≠] 0, |p.H (0, t, 0) / t - fderiv ℝ p.H (0, 0, 0) (0, 1, 0)| < L / 2 := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope_zero.mp hd).eventually
      (Metric.ball_mem_nhds _ (half_pos hL_pos))] with t ht
    simpa [hH0, Real.dist_eq, smul_eq_mul, div_eq_inv_mul] using ht
  have hhi : ∀ᶠ t : ℝ in 𝓝[≠] 0, C * |t| < L / 2 :=
    nhdsWithin_le_nhds <| (show Tendsto (fun t : ℝ => C * |t|) (𝓝 (0 : ℝ)) (𝓝 0) by
      simpa using (tendsto_const_nhds (x := C)).mul ((continuous_abs (G := ℝ)).tendsto 0)).eventually
      (gt_mem_nhds (half_pos hL_pos))
  obtain ⟨t, ⟨⟨ht_ne, ht_bd⟩, ht_lo⟩, ht_hi⟩ :=
    ((eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds hev_t)).and hlo).and hhi |>.exists
  have hdiv : |p.H (0, t, 0) / t| ≤ C * |t| := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr ht_ne)]
    calc |p.H (0, t, 0)| ≤ C * |t| ^ 2 := ht_bd
      _ = C * |t| * |t| := by ring
  have htri : L ≤ |p.H (0, t, 0) / t| + |p.H (0, t, 0) / t - fderiv ℝ p.H (0, 0, 0) (0, 1, 0)| := by
    have := abs_sub_le (fderiv ℝ p.H (0, 0, 0) (0, 1, 0)) (p.H (0, t, 0) / t) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at this; linarith
  linarith

theorem admissible_d11_H_zero {p : Model} (ha : admissible p) :
    iteratedDeriv 2 (fun u : ℝ => p.H (u, 0, 0)) 0 = 0 := by
  have hH0_g : p.H (0, 0, 0) = 0 := admissible_H_zero ha
  have hd1_g : fderiv ℝ p.H (0, 0, 0) (1, 0, 0) = 0 := admissible_d1_H_zero ha
  obtain ⟨_, _, C, hC, hev⟩ := ha
  let φ : ℝ → ℝ := fun u => p.H (u, 0, 0)
  have hφ_cd : ContDiffAt ℝ ∞ φ 0 :=
    ContDiffAt.comp (g := p.H) (f := fun u : ℝ => (u, (0 : ℝ), (0 : ℝ))) 0
      hev.self_of_nhds.1.1 (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
  have hφ0 : φ 0 = 0 := hH0_g
  have hφ1 : deriv φ 0 = 0 := by
    have hd : HasDerivAt φ (fderiv ℝ p.H (0, 0, 0) (1, 0, 0)) 0 :=
      (hev.self_of_nhds.1.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id 0).prodMk ((hasDerivAt_const 0 0).prodMk (hasDerivAt_const 0 0)))
    rw [hd.deriv, hd1_g]
  rw [show iteratedDeriv 2 φ 0 = deriv (deriv φ) 0 by simp [iteratedDeriv_succ]]
  by_contra hne
  set a2 := deriv (deriv φ) 0
  have ha2_pos : 0 < |a2| := abs_pos.mpr hne
  have hcont : ContinuousAt (fun t : ℝ => (t, (0 : ℝ), (0 : ℝ))) 0 :=
    (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousAt
  have hev_t : ∀ᶠ t : ℝ in 𝓝 0, |φ t| ≤ C * |t| ^ 3 := by
    filter_upwards [hcont.eventually hev] with t ht
    simpa [φ] using ht.2 le_rfl
  have hev_cd : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 φ t :=
    (hφ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hdd0 : HasDerivAt (deriv φ) a2 0 :=
    ((hφ_cd.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const |>.differentiableAt (by simp)).hasDerivAt
      |>.congr_of_eventuallyEq (Eventually.of_forall fun t => rfl)
  have hev_d : ∀ᶠ t : ℝ in 𝓝 0, |deriv φ t - a2 * t| ≤ (|a2| / 4) * |t| := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hdd0).eventually
      (Metric.ball_mem_nhds a2 (show 0 < |a2| / 4 by positivity))
    filter_upwards [eventually_nhdsWithin_iff.mp h] with t ht
    by_cases ht0 : t = 0
    · simp [ht0, hφ1]
    · have h1 : dist (t⁻¹ • (deriv φ (0 + t) - deriv φ 0)) a2 < |a2| / 4 := ht ht0
      rw [zero_add, hφ1, sub_zero, Real.dist_eq, smul_eq_mul] at h1
      have heq : |t⁻¹ * deriv φ t - a2| = |deriv φ t - a2 * t| / |t| := by
        rw [show t⁻¹ * deriv φ t - a2 = (deriv φ t - a2 * t) / t by field_simp [ht0], abs_div]
      rw [heq] at h1
      exact ((div_lt_iff₀ (abs_pos.mpr ht0)).mp h1).le
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp (hev_t.and (hev_cd.and hev_d))
  set t := min (r / 2) (|a2| / (8 * (C + 1)))
  have ht_pos : 0 < t := lt_min (half_pos hr_pos) (by positivity)
  have ht_r : t < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  let g : ℝ → ℝ := fun s => φ s - (a2 / 2) * s ^ 2
  have hg_d : ∀ s ∈ Icc 0 t, HasDerivWithinAt g (deriv φ s - a2 * s) (Icc 0 t) s := fun s hs => by
    have hcd := (hr_sub (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])).2.1
    have h1 : HasDerivAt φ (deriv φ s) s := (hcd.differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => (a2 / 2) * x ^ 2) (a2 * s) s :=
      ((hasDerivAt_pow 2 s).const_mul (a2 / 2)).congr_deriv (by ring)
    exact (h1.sub h2).hasDerivWithinAt
  have hg_bd : ∀ s ∈ Icc 0 t, ‖deriv φ s - a2 * s‖ ≤ (|a2| / 4) * t := fun s hs => by
    have h := (hr_sub (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])).2.2
    rw [Real.norm_eq_abs]; rw [abs_of_nonneg hs.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  have hmv : |g t - g 0| ≤ (|a2| / 4) * t * t := by
    have := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hg_d hg_bd
      ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩
    simpa [Real.norm_eq_abs, abs_of_pos ht_pos] using this
  have hφt : |φ t| ≤ C * t ^ 3 := by
    have h := (hr_sub (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith)).1
    rwa [abs_of_pos ht_pos] at h
  have ht_hi : C * t < |a2| / 8 := by
    have hle : t ≤ |a2| / (8 * (C + 1)) := min_le_right _ _
    have hpos : 0 < 8 * (C + 1) := by positivity
    calc C * t < (C + 1) * t := by nlinarith
      _ ≤ (C + 1) * (|a2| / (8 * (C + 1))) := by gcongr
      _ = |a2| / 8 := by field_simp [hpos.ne']
  have htri : (|a2| / 2) * t ^ 2 ≤ |φ t| + |g t - g 0| := by
    rw [show g 0 = 0 by simp [g, hφ0], sub_zero]
    have : |(a2 / 2) * t ^ 2| = (|a2| / 2) * t ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg t)]
    rw [← this, show (a2 / 2) * t ^ 2 = φ t - g t by simp [g]]; exact abs_sub _ _
  nlinarith [sq_pos_of_pos ht_pos]

def r0React (p : Model) : Reaction := fun x => x.1 ^ 2 + p.H x
def r0Slice (p : Model) : ℝ × ℝ → ℝ := fun uv => uv.1 ^ 2 + p.H (uv.1, uv.2, 0)

theorem f_zero {p : Model} (ha : admissible p) : p.f (0, 0, 0) = 0 := by
  simp [Model.f, admissible_H_zero ha]

theorem d1_f_zero {p : Model} (ha : admissible p) :
    fderiv ℝ p.f (0, 0, 0) (1, 0, 0) = 0 := by
  have hH := ha.2.2.choose_spec.2.self_of_nhds.1.1
  have hsq : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.1 ^ 2 - x.2.1)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, 0, 0) :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (0, 0, 0))).pow 2).sub
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).comp (0, 0, 0)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (0, 0, 0))))).congr_fderiv (by simp)
  have hd : HasFDerivAt p.f
      (((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) + fderiv ℝ p.H (0, 0, 0))
      (0, 0, 0) :=
    hsq.add (hH.differentiableAt (by simp)).hasFDerivAt
  rw [hd.fderiv]; simp [admissible_d1_H_zero ha]

theorem d2_f_eq_neg_one {p : Model} (ha : admissible p) :
    fderiv ℝ p.f (0, 0, 0) (0, 1, 0) = -1 := by
  have hH := ha.2.2.choose_spec.2.self_of_nhds.1.1
  have hsq : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.1 ^ 2 - x.2.1)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, 0, 0) :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (0, 0, 0))).pow 2).sub
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).comp (0, 0, 0)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (0, 0, 0))))).congr_fderiv (by simp)
  have hd : HasFDerivAt p.f
      (((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) + fderiv ℝ p.H (0, 0, 0))
      (0, 0, 0) :=
    hsq.add (hH.differentiableAt (by simp)).hasFDerivAt
  rw [hd.fderiv]; simp [admissible_d2_H_zero ha]

theorem d11_f_eq_two {p : Model} (ha : admissible p) :
    iteratedDeriv 2 (fun u : ℝ => p.f (u, 0, 0)) 0 = 2 := by
  have hH_cd : ContDiffAt ℝ ∞ (fun u : ℝ => p.H (u, 0, 0)) 0 :=
    ContDiffAt.comp (g := p.H) (f := fun u : ℝ => (u, (0 : ℝ), (0 : ℝ))) 0
      ha.2.2.choose_spec.2.self_of_nhds.1.1
      (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
  have hsq_cd : ContDiffAt ℝ ∞ (fun u : ℝ => u ^ 2) 0 := (contDiff_id.pow 2).contDiffAt
  have heq : (fun u : ℝ => p.f (u, 0, 0)) = (fun u => u ^ 2) + (fun u => p.H (u, 0, 0)) := by
    funext u; simp [Model.f]
  rw [heq, iteratedDeriv_add (hsq_cd.of_le (by simp)) (hH_cd.of_le (by simp)),
    admissible_d11_H_zero ha, add_zero]
  simp

theorem r0Slice_zero {p : Model} (ha : admissible p) : r0Slice p (0, 0) = 0 := by
  simp [r0Slice, admissible_H_zero ha]

theorem fderiv_r0Slice_zero {p : Model} (ha : admissible p) :
    fderiv ℝ (r0Slice p) (0, 0) = 0 := by
  have hH := ha.2.2.choose_spec.2.self_of_nhds.1.1
  have hinj : HasFDerivAt (fun uv : ℝ × ℝ => (uv.1, uv.2, (0 : ℝ)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ))) (0, 0) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk (hasFDerivAt_const (0 : ℝ) (0, 0)))
  have hsq : HasFDerivAt (fun uv : ℝ × ℝ => uv.1 ^ 2)
      ((2 * (0 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
    (hasFDerivAt_fst.pow 2).congr_fderiv (by simp)
  have hd : HasFDerivAt (r0Slice p)
      ((2 * (0 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (fderiv ℝ p.H (0, 0, 0)).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)))) (0, 0) :=
    hsq.add (HasFDerivAt.comp (g := p.H) (f := fun uv : ℝ × ℝ => (uv.1, uv.2, (0 : ℝ)))
      (0, 0) (hH.differentiableAt (by simp)).hasFDerivAt hinj)
  rw [hd.fderiv]
  refine ContinuousLinearMap.ext fun uv => ?_
  have hsplit : (uv.1, uv.2, (0 : ℝ)) =
      uv.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + uv.2 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [hsplit, map_add, map_smul, map_smul, admissible_d1_H_zero ha, admissible_d2_H_zero ha]
  simp

theorem exists_regular_ball {p : Model} (ha : admissible p) :
    ∃ R_reg > (0 : ℝ), ∃ C_r > (0 : ℝ),
      (∀ x ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) R_reg, regular p x) ∧
      (∀ uv ∈ Metric.closedBall (0 : ℝ × ℝ) R_reg,
        ContDiffAt ℝ ∞ (r0Slice p) uv ∧
        |r0Slice p uv| ≤ C_r * ‖uv‖ ^ 2 ∧
        ‖fderiv ℝ (r0Slice p) uv‖ ≤ C_r * ‖uv‖) := by
  have hreg_ev : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ × ℝ), regular p x := ha.2.2.choose_spec.2.mono fun _ h => h.1
  have hr_cd0 : ContDiffAt ℝ ∞ (r0Slice p) (0, 0) :=
    (contDiff_fst.pow 2).contDiffAt.add
      (ContDiffAt.comp (g := p.H) (f := fun uv : ℝ × ℝ => (uv.1, uv.2, (0 : ℝ))) (0, 0)
        hreg_ev.self_of_nhds.1 (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)))
  have hD2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ (r0Slice p))) (0, 0) :=
    ((hr_cd0.fderiv_right (m := 1) (by simp)).fderiv_right (m := 0) (by simp)).continuousAt
  set B₀ := ‖fderiv ℝ (fderiv ℝ (r0Slice p)) (0, 0)‖ + 1
  set M₂ := 4 * B₀
  have hM₂_ev : ∀ᶠ uv in 𝓝 (0 : ℝ × ℝ), ‖fderiv ℝ (fderiv ℝ (r0Slice p)) uv‖ ≤ M₂ := by
    have hD2_c : ∀ d₁ d₂ : ℝ × ℝ,
        ContinuousAt (fun uv => fderiv ℝ (fderiv ℝ (r0Slice p)) uv d₁ d₂) (0, 0) := fun d₁ d₂ =>
      (((hr_cd0.fderiv_right (m := 1) (by simp)).fderiv_right (m := 0) (by simp)).clm_apply
        contDiffAt_const |>.clm_apply contDiffAt_const).continuousAt
    have hbd_e : ∀ d₁ d₂ : ℝ × ℝ, ‖d₁‖ ≤ 1 → ‖d₂‖ ≤ 1 → ∀ᶠ uv in 𝓝 (0 : ℝ × ℝ),
        |fderiv ℝ (fderiv ℝ (r0Slice p)) uv d₁ d₂| ≤ B₀ := fun d₁ d₂ hd1 hd2 => by
      filter_upwards [(hD2_c d₁ d₂).eventually (Metric.ball_mem_nhds _ one_pos)] with uv huv
      rw [Real.dist_eq] at huv
      have hb0 : |fderiv ℝ (fderiv ℝ (r0Slice p)) (0, 0) d₁ d₂| ≤
          ‖fderiv ℝ (fderiv ℝ (r0Slice p)) (0, 0)‖ := by
        calc |fderiv ℝ (fderiv ℝ (r0Slice p)) (0, 0) d₁ d₂|
            ≤ ‖fderiv ℝ (fderiv ℝ (r0Slice p)) (0, 0) d₁‖ * ‖d₂‖ :=
              (fderiv ℝ (fderiv ℝ (r0Slice p)) (0, 0) d₁).le_opNorm d₂
          _ ≤ (‖fderiv ℝ (fderiv ℝ (r0Slice p)) (0, 0)‖ * ‖d₁‖) * ‖d₂‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ (r0Slice p)) (0, 0)).le_opNorm d₁) (norm_nonneg d₂)
          _ ≤ (‖fderiv ℝ (fderiv ℝ (r0Slice p)) (0, 0)‖ * 1) * 1 := by gcongr
          _ = ‖fderiv ℝ (fderiv ℝ (r0Slice p)) (0, 0)‖ := by ring
      linarith [abs_sub_abs_le_abs_sub (fderiv ℝ (fderiv ℝ (r0Slice p)) uv d₁ d₂)
        (fderiv ℝ (fderiv ℝ (r0Slice p)) (0, 0) d₁ d₂)]
    have h4 := ((hbd_e (1, 0) (1, 0) (by simp [Prod.norm_def]) (by simp [Prod.norm_def])).and
      (hbd_e (1, 0) (0, 1) (by simp [Prod.norm_def]) (by simp [Prod.norm_def]))).and
      ((hbd_e (0, 1) (1, 0) (by simp [Prod.norm_def]) (by simp [Prod.norm_def])).and
      (hbd_e (0, 1) (0, 1) (by simp [Prod.norm_def]) (by simp [Prod.norm_def])))
    filter_upwards [h4] with uv ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d₁ => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d₂ => ?_
    have hsp1 : d₁ = d₁.1 • ((1 : ℝ), (0 : ℝ)) + d₁.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hsp2 : d₂ = d₂.1 • ((1 : ℝ), (0 : ℝ)) + d₂.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have heq : fderiv ℝ (fderiv ℝ (r0Slice p)) uv d₁ d₂ =
        d₁.1 * d₂.1 * fderiv ℝ (fderiv ℝ (r0Slice p)) uv (1, 0) (1, 0) +
        d₁.1 * d₂.2 * fderiv ℝ (fderiv ℝ (r0Slice p)) uv (1, 0) (0, 1) +
        d₁.2 * d₂.1 * fderiv ℝ (fderiv ℝ (r0Slice p)) uv (0, 1) (1, 0) +
        d₁.2 * d₂.2 * fderiv ℝ (fderiv ℝ (r0Slice p)) uv (0, 1) (0, 1) := by
      conv_lhs => rw [hsp1, hsp2]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
    rw [Real.norm_eq_abs, heq]
    have hd11 : |d₁.1| ≤ ‖d₁‖ := le_max_left _ _
    have hd12 : |d₁.2| ≤ ‖d₁‖ := le_max_right _ _
    have hd21 : |d₂.1| ≤ ‖d₂‖ := le_max_left _ _
    have hd22 : |d₂.2| ≤ ‖d₂‖ := le_max_right _ _
    have hterm : ∀ (a b c : ℝ), |a| ≤ ‖d₁‖ → |b| ≤ ‖d₂‖ → |c| ≤ B₀ →
        |a * b * c| ≤ B₀ * ‖d₁‖ * ‖d₂‖ := fun a b c ha' hb' hc' => by
      rw [abs_mul, abs_mul]
      calc |a| * |b| * |c| ≤ (‖d₁‖ * ‖d₂‖) * B₀ :=
            mul_le_mul (mul_le_mul ha' hb' (abs_nonneg _) (norm_nonneg _)) hc' (abs_nonneg _) (by positivity)
        _ = B₀ * ‖d₁‖ * ‖d₂‖ := by ring
    have t1 := hterm d₁.1 d₂.1 _ hd11 hd21 h11
    have t2 := hterm d₁.1 d₂.2 _ hd11 hd22 h12
    have t3 := hterm d₁.2 d₂.1 _ hd12 hd21 h21
    have t4 := hterm d₁.2 d₂.2 _ hd12 hd22 h22
    have htr : |fderiv ℝ (fderiv ℝ (r0Slice p)) uv (1, 0) (1, 0) * (d₁.1 * d₂.1) +
        fderiv ℝ (fderiv ℝ (r0Slice p)) uv (1, 0) (0, 1) * (d₁.1 * d₂.2) +
        fderiv ℝ (fderiv ℝ (r0Slice p)) uv (0, 1) (1, 0) * (d₁.2 * d₂.1) +
        fderiv ℝ (fderiv ℝ (r0Slice p)) uv (0, 1) (0, 1) * (d₁.2 * d₂.2)| ≤
        |fderiv ℝ (fderiv ℝ (r0Slice p)) uv (1, 0) (1, 0) * (d₁.1 * d₂.1)| +
        |fderiv ℝ (fderiv ℝ (r0Slice p)) uv (1, 0) (0, 1) * (d₁.1 * d₂.2)| +
        |fderiv ℝ (fderiv ℝ (r0Slice p)) uv (0, 1) (1, 0) * (d₁.2 * d₂.1)| +
        |fderiv ℝ (fderiv ℝ (r0Slice p)) uv (0, 1) (0, 1) * (d₁.2 * d₂.2)| := by
      have a1 := abs_add_le (fderiv ℝ (fderiv ℝ (r0Slice p)) uv (1, 0) (1, 0) * (d₁.1 * d₂.1) +
          fderiv ℝ (fderiv ℝ (r0Slice p)) uv (1, 0) (0, 1) * (d₁.1 * d₂.2) +
          fderiv ℝ (fderiv ℝ (r0Slice p)) uv (0, 1) (1, 0) * (d₁.2 * d₂.1))
        (fderiv ℝ (fderiv ℝ (r0Slice p)) uv (0, 1) (0, 1) * (d₁.2 * d₂.2))
      have a2 := abs_add_le (fderiv ℝ (fderiv ℝ (r0Slice p)) uv (1, 0) (1, 0) * (d₁.1 * d₂.1) +
          fderiv ℝ (fderiv ℝ (r0Slice p)) uv (1, 0) (0, 1) * (d₁.1 * d₂.2))
        (fderiv ℝ (fderiv ℝ (r0Slice p)) uv (0, 1) (1, 0) * (d₁.2 * d₂.1))
      have a3 := abs_add_le (fderiv ℝ (fderiv ℝ (r0Slice p)) uv (1, 0) (1, 0) * (d₁.1 * d₂.1))
        (fderiv ℝ (fderiv ℝ (r0Slice p)) uv (1, 0) (0, 1) * (d₁.1 * d₂.2))
      linarith
    have htr' := by simpa only [mul_comm (_ : ℝ) (d₁.1 * _), mul_comm (_ : ℝ) (d₁.2 * _)] using htr
    simp only [M₂]; linarith
  have hcd_ev : ∀ᶠ uv in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ ∞ (r0Slice p) uv :=
    ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt.eventually
      (hreg_ev.mono fun x hx => hx.1)).mono fun uv hH =>
        (contDiff_fst.pow 2).contDiffAt.add
          (ContDiffAt.comp (g := p.H) (f := fun z : ℝ × ℝ => (z.1, z.2, (0 : ℝ))) uv
            hH (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hreg_ev
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp (hcd_ev.and hM₂_ev)
  set R_reg := min r₁ r₂ / 2
  have hR_pos : 0 < R_reg := half_pos (lt_min hr₁_pos hr₂_pos)
  have hsub1 : Metric.closedBall (0 : ℝ × ℝ × ℝ) R_reg ⊆ Metric.ball 0 r₁ :=
    Metric.closedBall_subset_ball (by
      have hmin : min r₁ r₂ ≤ r₁ := min_le_left _ _
      have hpos : 0 < min r₁ r₂ := lt_min hr₁_pos hr₂_pos
      simp only [R_reg]; linarith)
  have hsub2 : Metric.closedBall (0 : ℝ × ℝ) R_reg ⊆ Metric.ball 0 r₂ :=
    Metric.closedBall_subset_ball (by
      have hmin : min r₁ r₂ ≤ r₂ := min_le_right _ _
      have hpos : 0 < min r₁ r₂ := lt_min hr₁_pos hr₂_pos
      simp only [R_reg]; linarith)
  have hconv : Convex ℝ (Metric.closedBall (0 : ℝ × ℝ) R_reg) := convex_closedBall _ _
  have h0_mem : (0 : ℝ × ℝ) ∈ Metric.closedBall 0 R_reg := Metric.mem_closedBall_self hR_pos.le
  have hd1 : ∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) R_reg, DifferentiableAt ℝ (r0Slice p) z :=
    fun z hz => (hr₂ (hsub2 hz)).1.differentiableAt (by simp)
  have hd2 : ∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) R_reg, DifferentiableAt ℝ (fderiv ℝ (r0Slice p)) z :=
    fun z hz => ((hr₂ (hsub2 hz)).1.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hD2_bd : ∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) R_reg, ‖fderiv ℝ (fderiv ℝ (r0Slice p)) z‖ ≤ M₂ :=
    fun z hz => (hr₂ (hsub2 hz)).2
  refine ⟨R_reg, hR_pos, M₂, by positivity, fun x hx => hr₁ (hsub1 hx), fun uv huv => ?_⟩
  have htay := norm_taylor_rem_of_D2 hconv (by positivity : 0 ≤ M₂) hd1 hd2 hD2_bd h0_mem (by simpa using huv)
  rw [zero_add, show r0Slice p 0 = 0 from r0Slice_zero ha,
    show fderiv ℝ (r0Slice p) 0 = 0 from fderiv_r0Slice_zero ha, sub_zero,
    zero_apply, sub_zero, Real.norm_eq_abs] at htay
  have hlip := norm_fderiv_diff_le_of_second_bound hconv (by positivity : 0 ≤ M₂) hd2 hD2_bd h0_mem huv
  rw [show fderiv ℝ (r0Slice p) 0 = 0 from fderiv_r0Slice_zero ha, sub_zero, sub_zero] at hlip
  exact ⟨(hr₂ (hsub2 huv)).1, htay, hlip⟩

/-! ### 2. `rawNonlin`, `cutoffNonlin`, and representation via `reconCLM` -/

def rawNonlin (p : Model) (u v : X) : X :=
  bundle (pointwise p (r0React p) 0 u v)

def cutoffNonlin (p : Model) (R : ℝ) (n : ℕ) (z : X × X) : X :=
  cutoffX R z.1 • proj n (rawNonlin p z.1 z.2)

private lemma norm_pairValueCLM_le (p : Model) (hL : 0 < p.L) :
    ∃ C_sob > (0 : ℝ), ∀ u v : X, ‖pairValueCLM p hL (u, v)‖ ≤ C_sob * max ‖u‖ ‖v‖ := by
  refine ⟨‖pairValueCLM p hL‖ + 1, by positivity, fun u v => ?_⟩
  calc ‖pairValueCLM p hL (u, v)‖
      ≤ ‖pairValueCLM p hL‖ * ‖(u, v)‖ := (pairValueCLM p hL).le_opNorm (u, v)
    _ ≤ (‖pairValueCLM p hL‖ + 1) * max ‖u‖ ‖v‖ := by rw [Prod.norm_def]; gcongr; linarith

private lemma valueCLM_clamp_eq {p : Model} (hL : 0 < p.L) (w : X) {y : ℝ} (hy : y ∈ domK p) :
    valueCLM p hL w (Set.projIcc (-(p.L / 2)) (p.L / 2) (by linarith) y) = value p w y := by
  change value p w (Set.projIcc (-(p.L / 2)) (p.L / 2) (by linarith) y).val = value p w y
  rw [Set.projIcc_of_mem _ hy]

private lemma tendsto_value_proj_mem {p : Model} (hL : 0 < p.L) (u : X) {y : ℝ} (hy : y ∈ domK p) :
    Tendsto (fun N : ℕ => value p (proj N u) y) atTop (𝓝 (value p u y)) := by
  let cl : domK p := Set.projIcc (-(p.L / 2)) (p.L / 2) (by linarith) y
  have ht1 : Tendsto (fun N : ℕ => valueCLM p hL (proj N u)) atTop (𝓝 (valueCLM p hL u)) :=
    ((valueCLM p hL).continuous.tendsto u).comp (tendsto_proj u)
  have ht2 : Tendsto (fun N : ℕ => valueCLM p hL (proj N u) cl) atTop (𝓝 (valueCLM p hL u cl)) :=
    ((ContinuousMap.evalCLM ℝ cl).continuous.tendsto (valueCLM p hL u)).comp ht1
  have heq : ∀ w : X, valueCLM p hL w cl = value p w y := fun w => valueCLM_clamp_eq hL w hy
  exact (heq u ▸ ht2).congr fun N => heq (proj N u)

private lemma tendsto_mulCL2 {p : Model} (hL : 0 < p.L)
    {φN : ℕ → C(domK p, ℝ)} {φ₀ : C(domK p, ℝ)} {aN : ℕ → L2K p} {a₀ : L2K p}
    (hφ : Tendsto φN atTop (𝓝 φ₀)) (ha : Tendsto aN atTop (𝓝 a₀)) :
    Tendsto (fun N => mulCL2 p hL (φN N) (aN N)) atTop (𝓝 (mulCL2 p hL φ₀ a₀)) := by
  have hb : ‖mulCL2 p hL‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  have hm : ∀ φ g, ‖mulCL2 p hL φ g‖ ≤ ‖φ‖ * ‖g‖ := fun φ g =>
    ((mulCL2 p hL φ).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right (((mulCL2 p hL).le_opNorm φ).trans (by nlinarith [norm_nonneg φ]))
        (norm_nonneg g))
  rw [Metric.tendsto_atTop] at hφ ha ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hφ (min 1 (ε / (2 * (‖a₀‖ + 1)))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := ha (ε / (2 * (‖φ₀‖ + 1))) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have dφ : ‖φN n - φ₀‖ < min 1 (ε / (2 * (‖a₀‖ + 1))) := by
    simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn)
  have da : ‖aN n - a₀‖ < ε / (2 * (‖φ₀‖ + 1)) := by
    simpa [dist_eq_norm] using hN₂ n (le_of_max_le_right hn)
  have hsp : mulCL2 p hL (φN n) (aN n) - mulCL2 p hL φ₀ a₀ =
      mulCL2 p hL (φN n - φ₀) a₀ + mulCL2 p hL (φ₀ + (φN n - φ₀)) (aN n - a₀) := by
    simp only [map_add, map_sub, add_apply, sub_apply]; abel
  rw [hsp]
  have h1 : ‖mulCL2 p hL (φN n - φ₀) a₀‖ < ε / 2 :=
    (hm _ _).trans_lt (by
      have hpos : 0 < ‖a₀‖ + 1 := by positivity
      have := lt_of_lt_of_le dφ (min_le_right _ _)
      nlinarith [norm_nonneg a₀, norm_nonneg (φN n - φ₀), mul_div_cancel₀ ε (show 2 * (‖a₀‖ + 1) ≠ 0 by positivity)])
  have h2 : ‖mulCL2 p hL (φ₀ + (φN n - φ₀)) (aN n - a₀)‖ < ε / 2 :=
    (hm _ _).trans_lt (by
      have hnφ : ‖φ₀ + (φN n - φ₀)‖ ≤ ‖φ₀‖ + 1 :=
        (norm_add_le _ _).trans (add_le_add_right (dφ.le.trans (min_le_left _ _)) _)
      nlinarith [norm_nonneg φ₀, norm_nonneg (aN n - a₀), mul_div_cancel₀ ε (show 2 * (‖φ₀‖ + 1) ≠ 0 by positivity)])
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma nemytskii_eval_of_cont {K Λ E F : Type}
    [TopologicalSpace K] [TopologicalSpace Λ] [TopologicalSpace E]
    [TopologicalSpace F] [Zero F]
    {f : Λ × E → F} {q : Λ × C(K, E)}
    (hc : Continuous (fun t : K => f (q.1, q.2 t))) (t : K) :
    I41.nemytskiiMap f q t = f (q.1, q.2 t) := by
  simp only [I41.nemytskiiMap, dite_eq_left hc, ContinuousMap.coe_mk]

private lemma r0Slice_ftc_galerkin {p : Model} (hL : 0 < p.L) {R_reg : ℝ}
    (hreg : ∀ uv ∈ Metric.closedBall (0 : ℝ × ℝ) R_reg, ContDiffAt ℝ ∞ (r0Slice p) uv)
    {u v : X} {x : ℝ} (hx : x ∈ domK p) {N : ℕ} (hN1 : 1 ≤ N)
    (hNuv : ∀ t ∈ domK p, (value p (proj N u) t, value p (proj N v) t) ∈ Metric.closedBall 0 R_reg) :
    let f₁ : ℝ × (ℝ × ℝ) → ℝ := fun z => fderiv ℝ (r0Slice p) z.2 (1, 0)
    let f₂ : ℝ × (ℝ × ℝ) → ℝ := fun z => fderiv ℝ (r0Slice p) z.2 (0, 1)
    let qN : ℝ × C(domK p, ℝ × ℝ) := (0, pairValueCLM p hL (proj N u, proj N v))
    let gN : L2K p :=
      mulCL2 p hL (I41.nemytskiiMap f₁ qN) (sinPartialL2 p hL u N) +
      mulCL2 p hL (I41.nemytskiiMap f₂ qN) (sinPartialL2 p hL v N)
    r0Slice p (value p (proj N u) x, value p (proj N v) x) -
      r0Slice p (value p (proj N u) (-(p.L / 2)), value p (proj N v) (-(p.L / 2))) =
    ∫ t in -(p.L / 2)..x, (gN : ℝ → ℝ) t := by
  intro f₁ f₂ qN gN
  let clamp := Set.projIcc (-(p.L / 2)) (p.L / 2) (by linarith)
  have hcurve_c : Continuous (fun t : domK p => (value p (proj N u) t.val, value p (proj N v) t.val)) :=
    ((continuous_value hL (proj N u)).prodMk (continuous_value hL (proj N v))).comp continuous_subtype_val
  have hfd_c : ∀ dir : ℝ × ℝ,
      Continuous (fun t : domK p => fderiv ℝ (r0Slice p) (qN.2 t) dir) := fun dir =>
    continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (f := fun s : domK p => (value p (proj N u) s.val, value p (proj N v) s.val))
        ((((hreg _ (hNuv t.val t.property)).fderiv_right (m := 0) (by simp)).clm_apply
          contDiffAt_const).continuousAt) hcurve_c.continuousAt
  have hae : (gN : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))] fun t =>
      f₁ (0, (value p (proj N u) t, value p (proj N v) t)) * sinPartial p u N t +
      f₂ (0, (value p (proj N u) t, value p (proj N v) t)) * sinPartial p v N t := by
    filter_upwards [Lp.coeFn_add (mulCL2 p hL (I41.nemytskiiMap f₁ qN) (sinPartialL2 p hL u N))
        (mulCL2 p hL (I41.nemytskiiMap f₂ qN) (sinPartialL2 p hL v N)),
      mulCL2_coeFn hL (I41.nemytskiiMap f₁ qN) (sinPartialL2 p hL u N),
      mulCL2_coeFn hL (I41.nemytskiiMap f₂ qN) (sinPartialL2 p hL v N),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Ioc (a := -(p.L / 2)) (b := p.L / 2)
        (continuous_sinPartial p u N).continuousOn),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Ioc (a := -(p.L / 2)) (b := p.L / 2)
        (continuous_sinPartial p v N).continuousOn),
      ae_restrict_mem measurableSet_Ioc] with t hadd hm1 hm2 hs1 hs2 htm
    have hdom : t ∈ domK p := Ioc_subset_Icc_self htm
    have hcl : (clamp t).val = t := congrArg Subtype.val (Set.projIcc_of_mem _ hdom)
    have hp1 : I41.nemytskiiMap f₁ qN (clamp t) =
        f₁ (0, (value p (proj N u) t, value p (proj N v) t)) := by
      rw [nemytskii_eval_of_cont (hfd_c (1, 0))]
      change f₁ (0, (value p (proj N u) (clamp t).val, value p (proj N v) (clamp t).val)) = _
      rw [hcl]
    have hp2 : I41.nemytskiiMap f₂ qN (clamp t) =
        f₂ (0, (value p (proj N u) t, value p (proj N v) t)) := by
      rw [nemytskii_eval_of_cont (hfd_c (0, 1))]
      change f₂ (0, (value p (proj N u) (clamp t).val, value p (proj N v) (clamp t).val)) = _
      rw [hcl]
    rw [hadd, Pi.add_apply, hm1, hm2,
      show (sinPartialL2 p hL u N : ℝ → ℝ) t = sinPartial p u N t from hs1,
      show (sinPartialL2 p hL v N : ℝ → ℝ) t = sinPartial p v N t from hs2]
    change I41.nemytskiiMap f₁ qN (clamp t) * sinPartial p u N t +
      I41.nemytskiiMap f₂ qN (clamp t) * sinPartial p v N t = _
    rw [hp1, hp2]
  have hsub : Ioc (-(p.L / 2)) x ⊆ Ioc (-(p.L / 2)) (p.L / 2) := Ioc_subset_Ioc_right hx.2
  rw [intervalIntegral.integral_of_le hx.1,
    MeasureTheory.integral_congr_ae (hae.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono hsub le_rfl))),
    ← intervalIntegral.integral_of_le hx.1]
  have hd : ∀ t ∈ uIcc (-(p.L / 2)) x,
      HasDerivAt (fun s => r0Slice p (value p (proj N u) s, value p (proj N v) s))
        (f₁ (0, (value p (proj N u) t, value p (proj N v) t)) * sinPartial p u N t +
         f₂ (0, (value p (proj N u) t, value p (proj N v) t)) * sinPartial p v N t) t := fun t ht => by
    rw [uIcc_of_le hx.1] at ht
    have hfd := ((hreg _ (hNuv t ⟨ht.1, ht.2.trans hx.2⟩)).differentiableAt (by simp)).hasFDerivAt
    have hc := (hasDerivAt_value_proj p u hN1 t).prodMk (hasDerivAt_value_proj p v hN1 t)
    refine (hfd.comp_hasDerivAt t hc).congr_deriv ?_
    have hsp : (sinPartial p u N t, sinPartial p v N t) =
        sinPartial p u N t • ((1 : ℝ), (0 : ℝ)) + sinPartial p v N t • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsp, map_add, map_smul, map_smul]; simp [f₁, f₂, smul_eq_mul]; ring
  have hci : IntervalIntegrable (fun t =>
      f₁ (0, (value p (proj N u) t, value p (proj N v) t)) * sinPartial p u N t +
      f₂ (0, (value p (proj N u) t, value p (proj N v) t)) * sinPartial p v N t) volume (-(p.L / 2)) x := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hx.1]
    intro t ht
    have hdom : t ∈ domK p := ⟨ht.1, ht.2.trans hx.2⟩
    have hc := ((continuous_value hL (proj N u)).prodMk (continuous_value hL (proj N v))).continuousAt (x := t)
    have h1 := ContinuousAt.comp
      (g := fun uv : ℝ × ℝ => fderiv ℝ (r0Slice p) uv (1, 0))
      (f := fun s : ℝ => (value p (proj N u) s, value p (proj N v) s))
      ((((hreg _ (hNuv t hdom)).fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt) hc
    have h2 := ContinuousAt.comp
      (g := fun uv : ℝ × ℝ => fderiv ℝ (r0Slice p) uv (0, 1))
      (f := fun s : ℝ => (value p (proj N u) s, value p (proj N v) s))
      ((((hreg _ (hNuv t hdom)).fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt) hc
    exact ((h1.mul (continuous_sinPartial p u N).continuousAt).add
      (h2.mul (continuous_sinPartial p v N).continuousAt)).continuousWithinAt
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci).symm

private lemma isOpen_pairValue_ball {p : Model} (hL : 0 < p.L) (R : ℝ) :
    IsOpen {z : X × X | ∀ t : domK p, (value p z.1 t.val, value p z.2 t.val) ∈ Metric.ball 0 R} := by
  haveI : Nonempty (domK p) := domK_nonempty p hL
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hcp : IsCompact (Set.range fun t : domK p => (value p z.1 t.val, value p z.2 t.val)) :=
    isCompact_range (((continuous_value hL z.1).prodMk (continuous_value hL z.2)).comp continuous_subtype_val)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hcp.exists_thickening_subset_open Metric.isOpen_ball
    (by rintro _ ⟨t, rfl⟩; exact hz t)
  set r := δ / (‖pairValueCLM p hL‖ + 1)
  refine Filter.mem_of_superset (Metric.ball_mem_nhds z (by positivity : 0 < r)) fun z' hz' t => ?_
  refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨(value p z.1 t.val, value p z.2 t.val), ⟨t, rfl⟩, ?_⟩)
  have hpair : dist (value p z'.1 t.val, value p z'.2 t.val) (value p z.1 t.val, value p z.2 t.val) ≤
      ‖pairValueCLM p hL (z' - z)‖ := by
    rw [dist_eq_norm]
    have hsub : ((pairValueCLM p hL (z' - z)) t) =
        (value p z'.1 t.val, value p z'.2 t.val) - (value p z.1 t.val, value p z.2 t.val) := by
      rw [map_sub]; rfl
    rw [← hsub]; exact ContinuousMap.norm_coe_le_norm (pairValueCLM p hL (z' - z)) t
  have hd : ‖z' - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz'
  have hpos : 0 < ‖pairValueCLM p hL‖ + 1 := by positivity
  calc _ ≤ ‖pairValueCLM p hL‖ * ‖z' - z‖ := hpair.trans ((pairValueCLM p hL).le_opNorm _)
    _ < (‖pairValueCLM p hL‖ + 1) * r := by nlinarith [norm_nonneg (pairValueCLM p hL), norm_nonneg (z' - z)]
    _ = δ := by simp only [r]; field_simp [hpos.ne']

private lemma tendsto_integral_L2K_local {p : Model} (hL : 0 < p.L) {x : ℝ} (hx : x ∈ domK p)
    {gN : ℕ → L2K p} {g : L2K p} (hgN : Tendsto gN atTop (𝓝 g)) :
    Tendsto (fun N => ∫ t in -(p.L / 2)..x, (gN N : ℝ → ℝ) t) atTop
      (𝓝 (∫ t in -(p.L / 2)..x, (g : ℝ → ℝ) t)) := by
  rw [Metric.tendsto_atTop] at hgN ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hgN (ε / (Real.sqrt p.L + 1)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hsub : (∫ t in -(p.L / 2)..x, (gN n : ℝ → ℝ) t) - (∫ t in -(p.L / 2)..x, (g : ℝ → ℝ) t) =
      ∫ t in -(p.L / 2)..x, ((gN n - g : L2K p) : ℝ → ℝ) t := by
    have h1 : IntervalIntegrable (gN n : ℝ → ℝ) volume (-(p.L / 2)) x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
      exact (MeasureTheory.Integrable.mono_measure ((Lp.memLp (gN n)).integrable one_le_two)
        (Measure.restrict_mono (Ioc_subset_Ioc_right hx.2) le_rfl))
    have h2 : IntervalIntegrable (g : ℝ → ℝ) volume (-(p.L / 2)) x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
      exact (MeasureTheory.Integrable.mono_measure ((Lp.memLp g).integrable one_le_two)
        (Measure.restrict_mono (Ioc_subset_Ioc_right hx.2) le_rfl))
    rw [← intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_of_le hx.1,
      intervalIntegral.integral_of_le hx.1]
    have hae : (fun t => (gN n : ℝ → ℝ) t - (g : ℝ → ℝ) t) =ᵐ[volume.restrict (Ioc (-(p.L / 2)) x)]
        fun t => ((gN n - g : L2K p) : ℝ → ℝ) t :=
      (Lp.coeFn_sub (gN n) g).symm.filter_mono
        (MeasureTheory.ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hx.2) le_rfl))
    exact MeasureTheory.integral_congr_ae hae
  rw [hsub]
  have hbd := abs_integral_L2K_le hL ⟨le_rfl, by linarith⟩ hx (gN n - g)
  have hd : ‖gN n - g‖ < ε / (Real.sqrt p.L + 1) := by simpa [dist_eq_norm] using hN n hn
  have hpos : 0 < Real.sqrt p.L + 1 := by positivity
  calc |∫ t in -(p.L / 2)..x, ((gN n - g : L2K p) : ℝ → ℝ) t|
      ≤ Real.sqrt p.L * ‖gN n - g‖ := hbd
    _ < (Real.sqrt p.L + 1) * (ε / (Real.sqrt p.L + 1)) := by
        nlinarith [Real.sqrt_nonneg p.L, norm_nonneg (gN n - g)]
    _ = ε := by field_simp [hpos.ne']

private lemma rawNonlin_eq_recon {p : Model} (hL : 0 < p.L) {R_reg : ℝ}
    (hreg : ∀ uv ∈ Metric.closedBall (0 : ℝ × ℝ) R_reg, ContDiffAt ℝ ∞ (r0Slice p) uv)
    {u v : X} (huv : ∀ t : domK p, (value p u t.val, value p v t.val) ∈ Metric.ball 0 R_reg) :
    let q : ℝ × C(domK p, ℝ × ℝ) := (0, pairValueCLM p hL (u, v))
    let f₁ : ℝ × (ℝ × ℝ) → ℝ := fun z => fderiv ℝ (r0Slice p) z.2 (1, 0)
    let f₂ : ℝ × (ℝ × ℝ) → ℝ := fun z => fderiv ℝ (r0Slice p) z.2 (0, 1)
    let f₀ : ℝ × (ℝ × ℝ) → ℝ := fun z => r0Slice p z.2
    rawNonlin p u v =
      reconCLM p hL (I41.nemytskiiMap f₀ q,
        mulCL2 p hL (I41.nemytskiiMap f₁ q) (weakDerivCLM p hL u) +
        mulCL2 p hL (I41.nemytskiiMap f₂ q) (weakDerivCLM p hL v)) := by
  intro q f₁ f₂ f₀
  haveI : Nonempty (domK p) := domK_nonempty p hL
  let clamp := Set.projIcc (-(p.L / 2)) (p.L / 2) (by linarith)
  let w := I41.nemytskiiMap f₀ q
  let g := mulCL2 p hL (I41.nemytskiiMap f₁ q) (weakDerivCLM p hL u) +
    mulCL2 p hL (I41.nemytskiiMap f₂ q) (weakDerivCLM p hL v)
  have ht_uv : Tendsto (fun N : ℕ => (proj N u, proj N v)) atTop (𝓝 (u, v)) :=
    (tendsto_proj u).prodMk_nhds (tendsto_proj v)
  have hev_N : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧
      ∀ t ∈ domK p, (value p (proj N u) t, value p (proj N v) t) ∈ Metric.closedBall 0 R_reg :=
    (eventually_ge_atTop 1).and ((ht_uv.eventually ((isOpen_pairValue_ball hL R_reg).mem_nhds huv)).mono
      fun _ h t ht => Metric.ball_subset_closedBall (h ⟨t, ht⟩))
  have hw_eval : ∀ x : domK p, w x = r0Slice p (value p u x.val, value p v x.val) := fun x =>
    nemytskii_eval_of_cont (continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (f := fun s : domK p => (value p u s.val, value p v s.val))
        ((hreg _ (Metric.ball_subset_closedBall (huv t))).continuousAt)
        (((continuous_value hL u).prodMk (continuous_value hL v)).comp continuous_subtype_val).continuousAt) x
  have hf_open_c : ∀ {φ : ℝ × ℝ → ℝ},
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ) R_reg, ContDiffAt ℝ 0 φ z) →
      Tendsto (fun N : ℕ => I41.nemytskiiMap (fun z : ℝ × (ℝ × ℝ) => φ z.2)
        (0, pairValueCLM p hL (proj N u, proj N v))) atTop
        (𝓝 (I41.nemytskiiMap (fun z : ℝ × (ℝ × ℝ) => φ z.2) q)) := fun {φ} hφ => by
    have hev_φ : ∀ᶠ r in 𝓝 q, ∀ t : domK p,
        I41.nemytskiiMap (fun z : ℝ × (ℝ × ℝ) => φ z.2) r t = φ (r.2 t) :=
      I41.nemytskiiMap_eventuallyEq_of_continuous fun t =>
        ⟨univ ×ˢ Metric.ball 0 R_reg, (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, huv t⟩,
          fun z hz => ((hφ z.2 hz.2).continuousAt.comp continuousAt_snd).continuousWithinAt⟩
    have hcont : ContinuousAt (I41.nemytskiiMap (fun z : ℝ × (ℝ × ℝ) => φ z.2)) q :=
      (I41.contDiffAt_nemytskii_nat 0 (I41.nemytskiiMap (fun z : ℝ × (ℝ × ℝ) => φ z.2))
        (fun z : ℝ × (ℝ × ℝ) => φ z.2) q.1 q.2
        (fun t => ContDiffAt.comp (f := Prod.snd) _ (hφ _ (huv t)) contDiffAt_snd) hev_φ).continuousAt
    exact hcont.tendsto.comp (tendsto_const_nhds.prodMk_nhds
      (((pairValueCLM p hL).continuous.tendsto _).comp ht_uv))
  have hftc : ∀ x ∈ domK p,
      w (clamp x) - w ⟨-(p.L / 2), le_rfl, by linarith⟩ = ∫ t in -(p.L / 2)..x, (g : ℝ → ℝ) t := by
    intro x hx
    let gN : ℕ → L2K p := fun N =>
      mulCL2 p hL (I41.nemytskiiMap f₁ (0, pairValueCLM p hL (proj N u, proj N v))) (sinPartialL2 p hL u N) +
      mulCL2 p hL (I41.nemytskiiMap f₂ (0, pairValueCLM p hL (proj N u, proj N v))) (sinPartialL2 p hL v N)
    have hd_c : ∀ dir : ℝ × ℝ, ∀ z ∈ Metric.ball (0 : ℝ × ℝ) R_reg,
        ContDiffAt ℝ 0 (fun z => fderiv ℝ (r0Slice p) z dir) z := fun dir z hz =>
      ((hreg z (Metric.ball_subset_closedBall hz)).fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const
    have hgN_t : Tendsto gN atTop (𝓝 g) :=
      (tendsto_mulCL2 hL (hf_open_c (hd_c (1, 0))) (tendsto_sinPartialL2 p hL u)).add
        (tendsto_mulCL2 hL (hf_open_c (hd_c (0, 1))) (tendsto_sinPartialL2 p hL v))
    have hL_t : Tendsto (fun N =>
        r0Slice p (value p (proj N u) x, value p (proj N v) x) -
        r0Slice p (value p (proj N u) (-(p.L / 2)), value p (proj N v) (-(p.L / 2)))) atTop
        (𝓝 (w (clamp x) - w ⟨-(p.L / 2), le_rfl, by linarith⟩)) := by
      rw [hw_eval, show (clamp x).val = x from congrArg Subtype.val (Set.projIcc_of_mem _ hx), hw_eval]
      have h0 : -(p.L / 2) ∈ domK p := ⟨le_rfl, by linarith⟩
      exact ((hreg _ (Metric.ball_subset_closedBall (huv ⟨x, hx⟩))).continuousAt.tendsto.comp
        ((tendsto_value_proj_mem hL u hx).prodMk_nhds (tendsto_value_proj_mem hL v hx))).sub
        ((hreg _ (Metric.ball_subset_closedBall (huv ⟨-(p.L / 2), h0⟩))).continuousAt.tendsto.comp
        ((tendsto_value_proj_mem hL u h0).prodMk_nhds (tendsto_value_proj_mem hL v h0)))
    exact tendsto_nhds_unique hL_t ((tendsto_integral_L2K_local hL hx hgN_t).congr'
      (hev_N.mono fun N ⟨hN1, hNuv⟩ => (r0Slice_ftc_galerkin hL hreg hx hN1 hNuv).symm))
  have hres := (analysis_eq_reconCLM hL hftc).2
  have hae_w : analysis p (fun x => w (clamp x)) = pointwise p (r0React p) 0 u v := by
    funext j; unfold analysis pointwise; congr 1; congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht; dsimp only
    rw [hw_eval, show (clamp t).val = t from congrArg Subtype.val (Set.projIcc_of_mem _ ht)]; rfl
  rw [hae_w] at hres; exact hres

/-! ### 3. `ScaleSmoothOn` and quantitative bounds on `rawNonlin` and `cutoffNonlin` -/

private lemma scaleSmoothOn_rawNonlin {p : Model} (hL : 0 < p.L) {R_reg R₀ : ℝ}
    (hR₀_pos : 0 < R₀)
    (hreg : ∀ uv ∈ Metric.closedBall (0 : ℝ × ℝ) R_reg, ContDiffAt ℝ ∞ (r0Slice p) uv)
    (hsob : ∀ u v : X, ‖u‖ < R₀ → ‖v‖ < R₀ →
      ∀ t : domK p, (value p u t.val, value p v t.val) ∈ Metric.closedBall (0 : ℝ × ℝ) (R_reg / 2))
    (hsob_lt : ∀ u v : X, ‖u‖ < R₀ → ‖v‖ < R₀ →
      ∀ t : domK p, (value p u t.val, value p v t.val) ∈ Metric.ball (0 : ℝ × ℝ) R_reg)
    (m : ℕ) :
    ScaleSmoothOn m (Metric.ball (0 : X) R₀ ×ˢ Metric.ball (0 : X) R₀)
      (fun z : X × X => rawNonlin p z.1 z.2) := by
  haveI : Nonempty (domK p) := domK_nonempty p hL
  set S : Set (X × X) := Metric.ball (0 : X) R₀ ×ˢ Metric.ball (0 : X) R₀
  have hS_open : IsOpen S := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hR_reg_pos : 0 < R_reg := lt_of_le_of_lt dist_nonneg
    (Metric.mem_ball.mp (hsob_lt 0 0 (by simpa using hR₀_pos) (by simpa using hR₀_pos)
      ⟨-(p.L / 2), le_rfl, by linarith⟩))
  set U : Set (ℝ × (ℝ × ℝ)) := univ ×ˢ Metric.ball (0 : ℝ × ℝ) R_reg
  have hU_open : IsOpen U := isOpen_univ.prod Metric.isOpen_ball
  set C' : Set (ℝ × (ℝ × ℝ)) := Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℝ × ℝ) (3 * R_reg / 4)
  have hC'_cp : IsCompact C' := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hC'U : C' ⊆ U := fun ⟨_, _⟩ ⟨_, huv⟩ => ⟨trivial, Metric.closedBall_subset_ball (by linarith) huv⟩
  set SN' : Set (ℝ × C(domK p, ℝ × ℝ)) :=
    Ioo (-1 : ℝ) 1 ×ˢ {w : C(domK p, ℝ × ℝ) | ∀ t : domK p, w t ∈ Metric.ball (0 : ℝ × ℝ) (3 * R_reg / 4)}
  have hSN'_open : IsOpen SN' := isOpen_Ioo.prod <| by
    rw [isOpen_iff_mem_nhds]; intro w hw
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := (isCompact_range w.continuous).exists_thickening_subset_open
      Metric.isOpen_ball (by rintro _ ⟨t, rfl⟩; exact hw t)
    filter_upwards [Metric.ball_mem_nhds w hδ_pos] with w' hw' t
    exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨w t, ⟨t, rfl⟩,
      (ContinuousMap.dist_apply_le_dist t).trans_lt (Metric.mem_ball.mp hw')⟩)
  let Lq : (X × X) →L[ℝ] (ℝ × C(domK p, ℝ × ℝ)) := (0 : (X × X) →L[ℝ] ℝ).prod (pairValueCLM p hL)
  have hLq_maps : ∀ z ∈ S, Lq z ∈ SN' := fun z hz =>
    ⟨by change (0 : ℝ) ∈ Ioo (-1) 1; norm_num, fun t => Metric.closedBall_subset_ball (by linarith)
      (hsob z.1 z.2 (by simpa [Metric.mem_ball, dist_zero_right] using hz.1)
        (by simpa [Metric.mem_ball, dist_zero_right] using hz.2) t)⟩
  let f₀ : ℝ × (ℝ × ℝ) → ℝ := fun z => r0Slice p z.2
  let f₁ : ℝ × (ℝ × ℝ) → ℝ := fun z => fderiv ℝ (r0Slice p) z.2 (1, 0)
  let f₂ : ℝ × (ℝ × ℝ) → ℝ := fun z => fderiv ℝ (r0Slice p) z.2 (0, 1)
  have hf_cd : ∀ (φ : ℝ × ℝ → ℝ),
      (∀ uv ∈ Metric.closedBall (0 : ℝ × ℝ) R_reg, ContDiffAt ℝ ∞ φ uv) →
      ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (fun z : ℝ × (ℝ × ℝ) => φ z.2) U := fun φ hφ z hz =>
    ((ContDiffAt.comp (f := Prod.snd) z (hφ z.2 (Metric.ball_subset_closedBall hz.2)) contDiffAt_snd).of_le
      (by simp : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffWithinAt
  have hn_sm := fun (φ : ℝ × ℝ → ℝ) hφ =>
    (scaleSmoothOn_nemytskii m hU_open hC'_cp hC'U (hf_cd φ hφ) hSN'_open
      (fun q hq t => ⟨Ioo_subset_Icc_self hq.1, Metric.ball_subset_closedBall (hq.2 t)⟩)).comp_clm_left
      Lq hS_open hSN'_open hLq_maps
  have hn0 := hn_sm (r0Slice p) hreg
  have hn1 := hn_sm (fun uv => fderiv ℝ (r0Slice p) uv (1, 0)) fun uv huv =>
    ((hreg uv huv).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hn2 := hn_sm (fun uv => fderiv ℝ (r0Slice p) uv (0, 1)) fun uv huv =>
    ((hreg uv huv).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hwd_bd : ∀ (pr : X × X →L[ℝ] X) (hpr : ∀ z ∈ S, ‖pr z‖ < R₀),
      ScaleSmoothOn m S (fun z : X × X => weakDerivCLM p hL (pr z)) := fun pr hpr =>
    ScaleSmoothOn.comp_clm_left ((weakDerivCLM p hL).comp pr) hS_open Metric.isOpen_ball
      (fun z hz => by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt ((weakDerivCLM p hL).le_opNorm (pr z))
          (by nlinarith [norm_nonneg (weakDerivCLM p hL), hpr z hz]))
      (scaleSmoothOn_id_ball (Z := L2K p) (by positivity : 0 ≤ (‖weakDerivCLM p hL‖ + 1) * R₀) m)
  have hwd1 := hwd_bd (ContinuousLinearMap.fst ℝ X X) fun z hz => by
    simpa [Metric.mem_ball, dist_zero_right] using hz.1
  have hwd2 := hwd_bd (ContinuousLinearMap.snd ℝ X X) fun z hz => by
    simpa [Metric.mem_ball, dist_zero_right] using hz.2
  have hg := ScaleSmoothOn.add hS_open
    (ScaleSmoothOn.bilinear hS_open (mulCL2 p hL) hn1 hwd1)
    (ScaleSmoothOn.bilinear hS_open (mulCL2 p hL) hn2 hwd2)
  have hpair_l : ScaleSmoothOn m S (ContinuousLinearMap.inl ℝ C(domK p, ℝ) (L2K p) ∘
      fun z : X × X => I41.nemytskiiMap f₀ (Lq z)) :=
    ScaleSmoothOn.comp_clm_right hS_open (ContinuousLinearMap.inl ℝ C(domK p, ℝ) (L2K p)) hn0
  have hpair_r : ScaleSmoothOn m S (ContinuousLinearMap.inr ℝ C(domK p, ℝ) (L2K p) ∘
      fun z : X × X => mulCL2 p hL (I41.nemytskiiMap f₁ (Lq z)) (weakDerivCLM p hL z.1) +
        mulCL2 p hL (I41.nemytskiiMap f₂ (Lq z)) (weakDerivCLM p hL z.2)) :=
    ScaleSmoothOn.comp_clm_right hS_open (ContinuousLinearMap.inr ℝ C(domK p, ℝ) (L2K p)) hg
  have hpair : ScaleSmoothOn m S (fun z : X × X =>
      (I41.nemytskiiMap f₀ (Lq z),
        mulCL2 p hL (I41.nemytskiiMap f₁ (Lq z)) (weakDerivCLM p hL z.1) +
        mulCL2 p hL (I41.nemytskiiMap f₂ (Lq z)) (weakDerivCLM p hL z.2))) :=
    (ScaleSmoothOn.add hS_open hpair_l hpair_r).congr
      hS_open fun z _ => Prod.ext (by simp [Function.comp_apply]) (by simp [Function.comp_apply])
  have hrc := ScaleSmoothOn.comp_clm_right hS_open (reconCLM p hL) hpair
  exact hrc.congr hS_open fun z hz =>
    (rawNonlin_eq_recon hL hreg (hsob_lt z.1 z.2
      (by simpa [Metric.mem_ball, dist_zero_right] using hz.1)
      (by simpa [Metric.mem_ball, dist_zero_right] using hz.2))).symm

private lemma norm_rawNonlin_quad_le {p : Model} (hL : 0 < p.L) {R_reg C_r C_sob : ℝ}
    (hC_r : 0 < C_r) (hC_sob : 0 < C_sob)
    (hr0 : ∀ uv ∈ Metric.closedBall (0 : ℝ × ℝ) R_reg,
      ContDiffAt ℝ ∞ (r0Slice p) uv ∧ |r0Slice p uv| ≤ C_r * ‖uv‖ ^ 2 ∧
      ‖fderiv ℝ (r0Slice p) uv‖ ≤ C_r * ‖uv‖)
    (hsob : ∀ u v : X, ‖pairValueCLM p hL (u, v)‖ ≤ C_sob * max ‖u‖ ‖v‖)
    {u v : X} (huv : ∀ t : domK p, (value p u t.val, value p v t.val) ∈ Metric.ball 0 R_reg) :
    let C_rc := ‖reconCLM p hL‖ + 1
    let C_wd := ‖weakDerivCLM p hL‖ + 1
    let M := C_sob * max ‖u‖ ‖v‖
    ‖rawNonlin p u v‖ ≤ C_rc * (C_r * M ^ 2 + 2 * C_r * M * (C_wd * max ‖u‖ ‖v‖)) := by
  intro C_rc C_wd M
  haveI : Nonempty (domK p) := domK_nonempty p hL
  rw [rawNonlin_eq_recon hL (fun uv h => (hr0 uv h).1) huv]
  let q : ℝ × C(domK p, ℝ × ℝ) := (0, pairValueCLM p hL (u, v))
  let f₀ : ℝ × (ℝ × ℝ) → ℝ := fun z => r0Slice p z.2
  let f₁ : ℝ × (ℝ × ℝ) → ℝ := fun z => fderiv ℝ (r0Slice p) z.2 (1, 0)
  let f₂ : ℝ × (ℝ × ℝ) → ℝ := fun z => fderiv ℝ (r0Slice p) z.2 (0, 1)
  have hpt : ∀ t : domK p, ‖(value p u t.val, value p v t.val)‖ ≤ M := fun t =>
    (ContinuousMap.norm_coe_le_norm (pairValueCLM p hL (u, v)) t).trans (hsob u v)
  have h0_bd : ‖I41.nemytskiiMap f₀ q‖ ≤ C_r * M ^ 2 := by
    have hc : Continuous (fun t : domK p => f₀ (q.1, q.2 t)) :=
      continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (f := fun s : domK p => (value p u s.val, value p v s.val))
          ((hr0 _ (Metric.ball_subset_closedBall (huv t))).1.continuousAt)
          (((continuous_value hL u).prodMk (continuous_value hL v)).comp continuous_subtype_val).continuousAt
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
    rw [nemytskii_eval_of_cont hc]
    exact (hr0 _ (Metric.ball_subset_closedBall (huv t))).2.1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hpt t) 2) hC_r.le)
  have hd_bd : ∀ dir : ℝ × ℝ, ‖dir‖ ≤ 1 →
      ‖I41.nemytskiiMap (fun z : ℝ × (ℝ × ℝ) => fderiv ℝ (r0Slice p) z.2 dir) q‖ ≤ C_r * M := by
    intro dir hdir
    have hc : Continuous (fun t : domK p => fderiv ℝ (r0Slice p) (q.2 t) dir) :=
      continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (f := fun s : domK p => (value p u s.val, value p v s.val))
          ((((hr0 _ (Metric.ball_subset_closedBall (huv t))).1.fderiv_right (m := 0) (by simp)).clm_apply
            contDiffAt_const).continuousAt)
          (((continuous_value hL u).prodMk (continuous_value hL v)).comp continuous_subtype_val).continuousAt
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
    rw [nemytskii_eval_of_cont hc]
    calc ‖fderiv ℝ (r0Slice p) (q.2 t) dir‖
        ≤ ‖fderiv ℝ (r0Slice p) (q.2 t)‖ * ‖dir‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_r * ‖q.2 t‖) * 1 := mul_le_mul (hr0 _ (Metric.ball_subset_closedBall (huv t))).2.2 hdir
          (norm_nonneg _) (by positivity)
      _ ≤ C_r * M := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (hpt t) hC_r.le
  set g : L2K p := mulCL2 p hL (I41.nemytskiiMap f₁ q) (weakDerivCLM p hL u) +
    mulCL2 p hL (I41.nemytskiiMap f₂ q) (weakDerivCLM p hL v)
  have hm : ∀ (φ : C(domK p, ℝ)) (w : X), ‖φ‖ ≤ C_r * M → ‖w‖ ≤ max ‖u‖ ‖v‖ →
      ‖mulCL2 p hL φ (weakDerivCLM p hL w)‖ ≤ C_r * M * (C_wd * max ‖u‖ ‖v‖) := fun φ w hφ hw => by
    have hb1 : ‖mulCL2 p hL‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _
    have hb2 : ‖weakDerivCLM p hL w‖ ≤ C_wd * max ‖u‖ ‖v‖ :=
      ((weakDerivCLM p hL).le_opNorm w).trans (mul_le_mul (by linarith) hw (norm_nonneg w) (by positivity))
    calc ‖mulCL2 p hL φ (weakDerivCLM p hL w)‖
        ≤ ‖mulCL2 p hL‖ * ‖φ‖ * ‖weakDerivCLM p hL w‖ :=
          ((mulCL2 p hL φ).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right ((mulCL2 p hL).le_opNorm _) (norm_nonneg _))
      _ ≤ 1 * (C_r * M) * (C_wd * max ‖u‖ ‖v‖) := by gcongr
      _ = C_r * M * (C_wd * max ‖u‖ ‖v‖) := by ring
  have hg_bd : ‖g‖ ≤ 2 * C_r * M * (C_wd * max ‖u‖ ‖v‖) :=
    (norm_add_le _ _).trans (by
      linarith [hm (I41.nemytskiiMap f₁ q) u (hd_bd (1, 0) (by simp [Prod.norm_def])) (le_max_left _ _),
        hm (I41.nemytskiiMap f₂ q) v (hd_bd (0, 1) (by simp [Prod.norm_def])) (le_max_right _ _)])
  have hrc_le : ‖reconCLM p hL‖ ≤ C_rc := by simp [C_rc]
  calc ‖reconCLM p hL (I41.nemytskiiMap f₀ q, g)‖
      ≤ ‖reconCLM p hL‖ * max ‖I41.nemytskiiMap f₀ q‖ ‖g‖ := by
        have hle := (reconCLM p hL).le_opNorm (I41.nemytskiiMap f₀ q, g)
        rwa [Prod.norm_def] at hle
    _ ≤ C_rc * (‖I41.nemytskiiMap f₀ q‖ + ‖g‖) :=
        mul_le_mul hrc_le
          (max_le (by linarith [norm_nonneg g]) (by linarith [norm_nonneg (I41.nemytskiiMap f₀ q)]))
          (le_max_of_le_left (norm_nonneg _)) (by positivity)
    _ ≤ C_rc * (C_r * M ^ 2 + 2 * C_r * M * (C_wd * max ‖u‖ ‖v‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add h0_bd hg_bd) (by positivity)

private lemma fderiv_rawNonlin_zero {p : Model} (hL : 0 < p.L) {R₀ Cq : ℝ}
    (hR₀ : 0 < R₀) (hCq : 0 ≤ Cq)
    (hdiff : DifferentiableAt ℝ (fun z : X × X => rawNonlin p z.1 z.2) (0, 0))
    (hquad : ∀ z : X × X, ‖z‖ < R₀ → ‖rawNonlin p z.1 z.2‖ ≤ Cq * ‖z‖ ^ 2) :
    fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (0, 0) = 0 := by
  refine ContinuousLinearMap.ext fun y => ?_
  have h0v : rawNonlin p 0 0 = 0 := by
    have h := hquad (0, 0) (by simpa using hR₀); simp at h; exact h
  have h1 := hdiff.hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => rawNonlin p (t • y).1 (t • y).2)
      (fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (0, 0) y) 0 := by
    have hc : HasDerivAt (fun t : ℝ => t • y) y 0 :=
      ((hasDerivAt_id 0).smul_const y).congr_deriv (by simp)
    have hpt : (0 : ℝ) • y = (0, 0) := by rw [zero_smul]; rfl
    exact (hpt ▸ h1 : HasFDerivAt (fun z : X × X => rawNonlin p z.1 z.2)
      (fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (0, 0)) ((0 : ℝ) • y)).comp_hasDerivAt 0 hc
  have hnorm0 : ‖fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (0, 0) y‖ = 0 := by
    by_contra hne
    set L := ‖fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (0, 0) y‖
    have hL_pos : 0 < L := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hlo : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ‖t⁻¹ • rawNonlin p (t • y).1 (t • y).2 - fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (0, 0) y‖ < L / 2 := by
      have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd).eventually
        (Metric.ball_mem_nhds _ (half_pos hL_pos))
      filter_upwards [nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht) h] with t ht
      simpa [h0v, dist_eq_norm] using ht
    have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖y‖ < R₀ :=
      nhdsWithin_le_nhds <| ((show Tendsto (fun t : ℝ => t * ‖y‖) (𝓝 0) (𝓝 0) by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul tendsto_const_nhds).eventually (gt_mem_nhds hR₀))
    have ht2 : ∀ᶠ t : ℝ in 𝓝[>] 0, Cq * ‖y‖ ^ 2 * t < L / 2 :=
      nhdsWithin_le_nhds <| ((show Tendsto (fun t : ℝ => Cq * ‖y‖ ^ 2 * t) (𝓝 0) (𝓝 0) by
        simpa using (tendsto_const_nhds (x := Cq * ‖y‖ ^ 2)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))).eventually
        (gt_mem_nhds (half_pos hL_pos)))
    have hsm : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ) ∧ t * ‖y‖ < R₀ ∧ Cq * ‖y‖ ^ 2 * t < L / 2 :=
      Filter.Eventually.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)) (ht1.and ht2)
    obtain ⟨t, ⟨ht_pos, hty, hct⟩, hlt⟩ := (hsm.and hlo).exists
    have hbd := hquad (t • y) (by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; exact hty)
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at hbd
    have hdiv : ‖t⁻¹ • rawNonlin p (t • y).1 (t • y).2‖ ≤ Cq * ‖y‖ ^ 2 * t := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
      calc t⁻¹ * ‖rawNonlin p (t • y).1 (t • y).2‖ ≤ t⁻¹ * (Cq * (t * ‖y‖) ^ 2) :=
            mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr ht_pos.le)
        _ = Cq * ‖y‖ ^ 2 * t := by field_simp [show t ≠ 0 from ne_of_gt ht_pos]
    have htri : L ≤ ‖t⁻¹ • rawNonlin p (t • y).1 (t • y).2‖ +
        ‖t⁻¹ • rawNonlin p (t • y).1 (t • y).2 - fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (0, 0) y‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub
        (fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (0, 0) y) (t⁻¹ • rawNonlin p (t • y).1 (t • y).2) 0
      rw [sub_zero, sub_zero, norm_sub_rev] at this; linarith
    linarith
  exact norm_eq_zero.mp hnorm0

private lemma norm_fderiv_u_cutoffNonlin_le {p : Model} (hL : 0 < p.L)
    {R R_max C_rc C_r C_sob C_wd C_cut C_Du : ℝ}
    (hR_pos : 0 < R) (hR_le : R ≤ R_max) (hC_cut : 0 ≤ C_cut) (hC_Du : 0 ≤ C_Du)
    (hcut_d1 : ∀ t : ℝ, |deriv cutoffBump t| ≤ C_cut)
    (hraw_cd : ContDiffOn ℝ 1 (fun z : X × X => rawNonlin p z.1 z.2)
      (Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max)))
    (hraw_q : ∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max →
      ‖rawNonlin p u v‖ ≤ C_rc * (C_r * (C_sob * max ‖u‖ ‖v‖) ^ 2 +
        2 * C_r * (C_sob * max ‖u‖ ‖v‖) * (C_wd * max ‖u‖ ‖v‖)))
    (hDu_lin : ∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max →
      ‖fderiv ℝ (fun u' => rawNonlin p u' v) u‖ ≤ C_Du * max ‖u‖ ‖v‖)
    (hC_r : 0 ≤ C_r) (hC_sob : 0 ≤ C_sob) (hC_rc : 0 ≤ C_rc) (hC_wd : 0 ≤ C_wd)
    (n : ℕ) {u v : X} (hv : ‖v‖ < R) :
    ‖fderiv ℝ (fun u' => cutoffNonlin p R n (u', v)) u‖ ≤
      (4 * C_cut * C_rc * (C_r * (2 * C_sob) ^ 2 + 8 * C_r * C_sob * C_wd) + 2 * C_Du + 1) * R := by
  by_cases hu : 2 * R < ‖u‖
  · have hev : (fun u' => cutoffNonlin p R n (u', v)) =ᶠ[𝓝 u] fun _ => (0 : X) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hu] with u' hu'
      simp [cutoffNonlin, cutoffX_eq_zero_of_ge hR_pos hu'.le]
    have hfd0 : fderiv ℝ (fun u' => cutoffNonlin p R n (u', v)) u = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply 0
    rw [hfd0]; simp; positivity
  · have hu_le : ‖u‖ ≤ 2 * R := not_lt.mp hu
    have hmem : (u, v) ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max) :=
      ⟨by simpa [Metric.mem_ball, dist_zero_right] using (by linarith : ‖u‖ < 3 * R_max),
       by simpa [Metric.mem_ball, dist_zero_right] using (by linarith : ‖v‖ < 3 * R_max)⟩
    have hcut_d : HasFDerivAt (cutoffX R)
        ((deriv cutoffBump (inner ℝ u u / R ^ 2)) • ((2 / R ^ 2) • innerSL ℝ u)) u := by
      have hq : HasFDerivAt (fun u' : X => inner ℝ u' u' / R ^ 2) ((2 / R ^ 2) • innerSL ℝ u) u := by
        have hb : HasFDerivAt (fun p : X × X => innerSL ℝ p.1 p.2) _ (u, u) :=
          (innerSL ℝ).isBoundedBilinearMap.hasFDerivAt (u, u)
        have hcomp := (HasFDerivAt.comp (g := fun p : X × X => innerSL ℝ p.1 p.2)
          (f := fun u' : X => (u', u')) u hb
          ((hasFDerivAt_id u).prodMk (hasFDerivAt_id u))).const_mul (R ^ 2)⁻¹
        refine (hcomp.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun u' => by
          change inner ℝ u' u' / R ^ 2 = (R ^ 2)⁻¹ * inner ℝ u' u'; rw [div_eq_inv_mul])
        ext w; change (R ^ 2)⁻¹ * (inner ℝ u w + inner ℝ w u) = (2 / R ^ 2) * inner ℝ u w
        rw [real_inner_comm w u]; ring
      exact ((cutoffBump.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt.comp_hasFDerivAt
        u hq).congr_fderiv (by ext w; simp)
    have hmem_open : IsOpen (Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max)) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hraw_d : DifferentiableAt ℝ (fun u' : X => rawNonlin p u' v) u :=
      DifferentiableAt.comp (g := fun z : X × X => rawNonlin p z.1 z.2)
        (f := fun u' : X => (u', v)) u
        ((hraw_cd.differentiableOn one_ne_zero (u, v) hmem).differentiableAt (hmem_open.mem_nhds hmem))
        ((hasFDerivAt_id u).prodMk (hasFDerivAt_const v u)).differentiableAt
    have hpr_d : HasFDerivAt (fun u' : X => proj n (rawNonlin p u' v))
        ((projCLM n).comp (fderiv ℝ (fun u' : X => rawNonlin p u' v) u)) u :=
      ((projCLM n).hasFDerivAt.comp u hraw_d.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun u' => (projCLM_eq_proj n _).symm)
    change ‖fderiv ℝ (fun u' => cutoffX R u' • proj n (rawNonlin p u' v)) u‖ ≤ _
    rw [show fderiv ℝ (fun u' => cutoffX R u' • proj n (rawNonlin p u' v)) u = _ from
      (hcut_d.smul hpr_d).fderiv]
    have hnp : ‖projCLM n‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul, projCLM_eq_proj]; exact norm_proj_le n w
    have hm : max ‖u‖ ‖v‖ ≤ 2 * R := max_le hu_le (by linarith)
    have h1 : ‖cutoffX R u • (projCLM n).comp (fderiv ℝ (fun u' => rawNonlin p u' v) u)‖ ≤ 2 * C_Du * R := by
      rw [norm_smul, Real.norm_of_nonneg (cutoffX_nonneg R u)]
      calc cutoffX R u * ‖(projCLM n).comp (fderiv ℝ (fun u' => rawNonlin p u' v) u)‖
          ≤ 1 * (‖projCLM n‖ * ‖fderiv ℝ (fun u' => rawNonlin p u' v) u‖) :=
            mul_le_mul (cutoffX_le_one R u) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * (C_Du * max ‖u‖ ‖v‖)) := by gcongr; exact hDu_lin u v (by linarith) (by linarith)
        _ ≤ 2 * C_Du * R := by nlinarith
    have hnorm_in : ‖innerSL ℝ u‖ ≤ 2 * R := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w =>
      (abs_real_inner_le_norm u w).trans (mul_le_mul_of_nonneg_right hu_le (norm_nonneg w))
    have hnorm_L : ‖(deriv cutoffBump (inner ℝ u u / R ^ 2)) • ((2 / R ^ 2) • innerSL ℝ u)‖ ≤
        4 * C_cut / R := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / R ^ 2)]
      calc |deriv cutoffBump _| * ((2 / R ^ 2) * ‖innerSL ℝ u‖)
          ≤ C_cut * ((2 / R ^ 2) * (2 * R)) := by gcongr; exact hcut_d1 _
        _ = 4 * C_cut / R := by field_simp [hR_pos.ne']; ring
    have hraw_b : ‖proj n (rawNonlin p u v)‖ ≤
        C_rc * (C_r * (2 * C_sob) ^ 2 + 8 * C_r * C_sob * C_wd) * R ^ 2 := by
      refine (norm_proj_le n _).trans ((hraw_q u v (by linarith) (by linarith)).trans ?_)
      calc C_rc * (C_r * (C_sob * max ‖u‖ ‖v‖) ^ 2 + 2 * C_r * (C_sob * max ‖u‖ ‖v‖) * (C_wd * max ‖u‖ ‖v‖))
          ≤ C_rc * (C_r * (C_sob * (2 * R)) ^ 2 + 2 * C_r * (C_sob * (2 * R)) * (C_wd * (2 * R))) := by gcongr
        _ = C_rc * (C_r * (2 * C_sob) ^ 2 + 8 * C_r * C_sob * C_wd) * R ^ 2 := by ring
    have h2 : ‖((deriv cutoffBump (inner ℝ u u / R ^ 2)) • ((2 / R ^ 2) • innerSL ℝ u)).smulRight
        (proj n (rawNonlin p u v))‖ ≤
        4 * C_cut * C_rc * (C_r * (2 * C_sob) ^ 2 + 8 * C_r * C_sob * C_wd) * R := by
      have hsr : ‖((deriv cutoffBump (inner ℝ u u / R ^ 2)) • ((2 / R ^ 2) • innerSL ℝ u)).smulRight
          (proj n (rawNonlin p u v))‖ ≤
          ‖(deriv cutoffBump (inner ℝ u u / R ^ 2)) • ((2 / R ^ 2) • innerSL ℝ u)‖ *
          ‖proj n (rawNonlin p u v)‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
          rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ w) (norm_nonneg _)
            |>.trans_eq (by ring)
      calc _ ≤ ‖(deriv cutoffBump (inner ℝ u u / R ^ 2)) • ((2 / R ^ 2) • innerSL ℝ u)‖ *
            ‖proj n (rawNonlin p u v)‖ := hsr
        _ ≤ (4 * C_cut / R) * (C_rc * (C_r * (2 * C_sob) ^ 2 + 8 * C_r * C_sob * C_wd) * R ^ 2) :=
            mul_le_mul hnorm_L hraw_b (norm_nonneg _) (by positivity)
        _ = 4 * C_cut * C_rc * (C_r * (2 * C_sob) ^ 2 + 8 * C_r * C_sob * C_wd) * R := by
            field_simp [hR_pos.ne']
    exact (norm_add_le _ _).trans (by nlinarith)

private lemma cutoffNonlin_eq_F_add_proj {p : Model} (hL : 0 < p.L) {R : ℝ} (hR : 0 < R)
    (n : ℕ) {u v : X} (hu : ‖u‖ ≤ R) (huv_r : ∀ x ∈ domK p, regular p (value p u x, value p v x, 0)) :
    cutoffNonlin p R n (u, v) = F p n 0 u v + proj n v := by
  rw [cutoffNonlin, cutoffX_eq_one_of_le hR hu, one_smul]
  have hsf' := safe_of_regular_range hL huv_r
  have hf_ii : ∀ j : ℕ, IntervalIntegrable
      (fun x => p.f (value p u x, value p v x, 0) * mode p j x) volume (-(p.L / 2)) (p.L / 2) := fun j => by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le (by linarith)]
    intro x hx
    have hc : ContinuousAt (fun t : ℝ => (value p u t, value p v t, (0 : ℝ))) x :=
      ((continuous_value hL u).prodMk ((continuous_value hL v).prodMk continuous_const)).continuousAt
    exact ((ContinuousAt.comp (g := p.f) (f := fun t : ℝ => (value p u t, value p v t, (0 : ℝ)))
      (contDiffAt_f_reaction (huv_r x hx).1).continuousAt hc).mul
      (continuous_mode p j).continuousAt).continuousWithinAt
  have hpt_eq : pointwise p (r0React p) 0 u v = fun j => pointwise p p.f 0 u v j + v j := by
    funext j
    rw [(analysis_value_eq hL v j).symm]; unfold pointwise analysis
    have hv_ii : IntervalIntegrable (fun x => value p v x * mode p j x) volume (-(p.L / 2)) (p.L / 2) :=
      ((continuous_value hL v).mul (continuous_mode p j)).intervalIntegrable _ _
    rw [← add_div, ← mul_add, ← intervalIntegral.integral_add (hf_ii j) hv_ii]
    congr 1; congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    change r0React p _ * _ = p.f _ * _ + value p v x * _; simp [Model.f, r0React]; ring
  have hr0_mem : Memℓp (pointwise p (r0React p) 0 u v) 2 := by
    rw [hpt_eq]; exact hsf'.2.1.add (lp.memℓp v)
  unfold rawNonlin F
  rw [show proj n (bundle (pointwise p p.f 0 u v)) + proj n v =
    projCLM n (bundle (pointwise p p.f 0 u v)) + projCLM n v by simp [projCLM_eq_proj],
    ← map_add (projCLM n), projCLM_eq_proj]
  congr 1; ext j
  rw [bundle_apply_of_mem hr0_mem, lp.coeFn_add, Pi.add_apply, bundle_apply_of_mem hsf'.2.1, hpt_eq]

/-- Existence of a uniform cutoff radius `R_max > 0` for Lemma 3.1. -/
theorem exists_cutoff_radius {p : Model} (ha : admissible p) :
    ∃ R_max > (0 : ℝ), ∃ C₁ > (0 : ℝ),
      ∀ R ∈ Ioc (0 : ℝ) R_max, ∀ V₀ ∈ Ioc (0 : ℝ) R,
        (∀ u v : X, ‖u‖ < 3 * R → ‖v‖ < V₀ → safe p 0 u v) ∧
        (∀ n : ℕ, ScaleSmoothOn 5 (univ ×ˢ Metric.ball (0 : X) V₀) (cutoffNonlin p R n)) ∧
        (∀ n : ℕ, ∀ u v : X, ‖v‖ < R →
          ‖fderiv ℝ (fun u' => cutoffNonlin p R n (u', v)) u‖ ≤ C₁ * R) ∧
        (∀ n : ℕ, ∀ u v : X, ‖v‖ < R →
          ‖fderiv ℝ (fun v' => cutoffNonlin p R n (u, v')) v‖ ≤ C₁ * R) ∧
        (∀ n : ℕ, ∀ u v : X, ‖u‖ ≤ R → ‖v‖ < R →
          cutoffNonlin p R n (u, v) = F p n 0 u v + proj n v) := by
  have hL : 0 < p.L := ha.1
  obtain ⟨R_reg, hR_reg, C_r, hC_r, hreg_ball, hr0_ball⟩ := exists_regular_ball ha
  obtain ⟨C_sob, hC_sob, hsob_bd⟩ := norm_pairValueCLM_le p hL
  obtain ⟨C_cut, hC_cut, hcut_d1'⟩ := cutoffBump_iteratedDeriv_bound 1
  have hcut_d1 : ∀ t : ℝ, |deriv cutoffBump t| ≤ C_cut := fun t => by
    simpa [iteratedDeriv_one] using hcut_d1' t
  set R_max := R_reg / (12 * C_sob)
  have hR_max : 0 < R_max := by positivity
  have hsob_half : ∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max →
      ∀ t : domK p, (value p u t.val, value p v t.val) ∈ Metric.closedBall (0 : ℝ × ℝ) (R_reg / 2) := by
    intro u v hu hv t; rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := (ContinuousMap.norm_coe_le_norm (pairValueCLM p hL (u, v)) t).trans (hsob_bd u v)
    have hm : max ‖u‖ ‖v‖ ≤ 3 * R_max := max_le hu.le hv.le
    calc _ ≤ C_sob * (3 * R_max) := h1.trans (by gcongr)
      _ = R_reg / 4 := by simp only [R_max]; field_simp [hC_sob.ne']; ring
      _ ≤ R_reg / 2 := by linarith
  have hsob_lt : ∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max →
      ∀ t : domK p, (value p u t.val, value p v t.val) ∈ Metric.ball (0 : ℝ × ℝ) R_reg :=
    fun u v hu hv t => Metric.closedBall_subset_ball (by linarith) (hsob_half u v hu hv t)
  have hraw_sm := scaleSmoothOn_rawNonlin hL (by positivity) (fun uv huv => (hr0_ball uv huv).1)
    hsob_half hsob_lt 5
  set C_rc := ‖reconCLM p hL‖ + 1
  set C_wd := ‖weakDerivCLM p hL‖ + 1
  have hraw_q : ∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max →
      ‖rawNonlin p u v‖ ≤ C_rc * (C_r * (C_sob * max ‖u‖ ‖v‖) ^ 2 +
        2 * C_r * (C_sob * max ‖u‖ ‖v‖) * (C_wd * max ‖u‖ ‖v‖)) :=
    fun u v hu hv => norm_rawNonlin_quad_le hL hC_r hC_sob hr0_ball hsob_bd (hsob_lt u v hu hv)
  obtain ⟨M2, hM2, hraw_D2⟩ := hraw_sm.2.2.2.1
  have hfd0 := fderiv_rawNonlin_zero hL (by positivity : 0 < 3 * R_max)
    (by positivity : 0 ≤ C_rc * (C_r * C_sob ^ 2 + 2 * C_r * C_sob * C_wd))
    ((hraw_sm.contDiffOn_one.differentiableOn one_ne_zero (0, 0)
      ⟨Metric.mem_ball_self (by positivity : 0 < 3 * R_max),
       Metric.mem_ball_self (by positivity : 0 < 3 * R_max)⟩).differentiableAt
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self (by positivity : 0 < 3 * R_max),
         Metric.mem_ball_self (by positivity : 0 < 3 * R_max)⟩))
    (fun z hz => by
      have hz' : max ‖z.1‖ ‖z.2‖ < 3 * R_max := by rwa [Prod.norm_def] at hz
      have h := hraw_q z.1 z.2 (lt_of_le_of_lt (le_max_left _ _) hz') (lt_of_le_of_lt (le_max_right _ _) hz')
      rw [Prod.norm_def]
      exact h.trans_eq (by ring))
  have hD_lin : ∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max →
      ‖fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (u, v)‖ ≤ (M2 + 1) * max ‖u‖ ‖v‖ := by
    intro u v hu hv
    have hmem : (u, v) ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max) :=
      ⟨by simpa [Metric.mem_ball, dist_zero_right] using hu,
       by simpa [Metric.mem_ball, dist_zero_right] using hv⟩
    have h0m : ((0 : X), (0 : X)) ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max) :=
      ⟨Metric.mem_ball_self (by positivity : 0 < 3 * R_max),
       Metric.mem_ball_self (by positivity : 0 < 3 * R_max)⟩
    have hlip := norm_fderiv_diff_le_of_second_bound ((convex_ball _ _).prod (convex_ball _ _)) hM2
      (fun z hz => (hraw_sm.2.2.2.2.contDiffOn_one.differentiableOn one_ne_zero z hz).differentiableAt
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hz))
      hraw_D2 h0m hmem
    rw [show (u, v) - ((0 : X), (0 : X)) = (u, v) from sub_zero _, hfd0, sub_zero, Prod.norm_def] at hlip
    exact hlip.trans (by gcongr; linarith)
  have hDu_lin : ∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max →
      ‖fderiv ℝ (fun u' => rawNonlin p u' v) u‖ ≤ (M2 + 1) * max ‖u‖ ‖v‖ := by
    intro u v hu hv
    have hmem : (u, v) ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max) :=
      ⟨by simpa [Metric.mem_ball, dist_zero_right] using hu,
       by simpa [Metric.mem_ball, dist_zero_right] using hv⟩
    have hd := (hraw_sm.contDiffOn_one.differentiableOn one_ne_zero (u, v) hmem).differentiableAt
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem)
    have hfd_eq : fderiv ℝ (fun u' => rawNonlin p u' v) u =
        (fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (u, v)).comp (ContinuousLinearMap.inl ℝ X X) :=
      (HasFDerivAt.comp (g := fun z : X × X => rawNonlin p z.1 z.2)
        (f := fun u' : X => (u', v)) u hd.hasFDerivAt
        ((hasFDerivAt_id u).prodMk (hasFDerivAt_const v u))).fderiv
    rw [hfd_eq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hD_lin u v hu hv)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Prod.norm_def])
        (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  set C₁ := 4 * C_cut * C_rc * (C_r * (2 * C_sob) ^ 2 + 8 * C_r * C_sob * C_wd) + 2 * (M2 + 1) + 1
  refine ⟨R_max, hR_max, C₁, by positivity, fun R hR V₀ hV₀ => ?_⟩
  have huv_reg : ∀ u v : X, ‖u‖ < 3 * R → ‖v‖ < R →
      ∀ x ∈ domK p, regular p (value p u x, value p v x, 0) := fun u v hu hv x hx =>
    hreg_ball _ (by
      have hp := hsob_half u v (by linarith [hR.2]) (by linarith [hR.2]) ⟨x, hx⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hp ⊢
      rw [Prod.norm_def] at hp
      exact show max ‖value p u x‖ (max ‖value p v x‖ ‖(0 : ℝ)‖) ≤ R_reg by
        rw [norm_zero, max_eq_left (norm_nonneg _)]; linarith)
  refine ⟨fun u v hu hv => safe_of_regular_range hL (huv_reg u v hu (by linarith [hV₀.2])),
    fun n => ?_,
    fun n u v hv => norm_fderiv_u_cutoffNonlin_le hL hR.1 hR.2 hC_cut (by positivity)
      hcut_d1 hraw_sm.contDiffOn_one hraw_q hDu_lin hC_r.le hC_sob.le (by positivity) (by positivity) n hv,
    fun n u v hv => ?_,
    fun n u v hu hv => cutoffNonlin_eq_F_add_proj hL hR.1 n hu (huv_reg u v (by linarith [hR.1]) hv)⟩
  · set S₁ : Set (X × X) := {u : X | 2 * R < ‖u‖} ×ˢ Metric.ball (0 : X) V₀
    set S₂ : Set (X × X) := Metric.ball (0 : X) (3 * R) ×ˢ Metric.ball (0 : X) V₀
    have hS₁ : IsOpen S₁ := (isOpen_lt continuous_const continuous_norm).prod Metric.isOpen_ball
    have hS₂ : IsOpen S₂ := Metric.isOpen_ball.prod Metric.isOpen_ball
    have hm1 : ScaleSmoothOn 5 S₁ (cutoffNonlin p R n) :=
      (ScaleSmoothOn.zero hS₁ 5).congr hS₁ fun z hz => by
        simp [cutoffNonlin, cutoffX_eq_zero_of_ge hR.1 hz.1.le]
    have hcut_sm := (scaleSmoothOn_cutoffX hR.1 (by linarith [hR.1] : 0 ≤ 3 * R) 5).comp_clm_left
      (ContinuousLinearMap.fst ℝ X X) hS₂ Metric.isOpen_ball fun z hz => hz.1
    have hproj_raw := ((hraw_sm.comp_clm_left (ContinuousLinearMap.id ℝ (X × X)) hS₂
      (Metric.isOpen_ball.prod Metric.isOpen_ball) fun z hz =>
        ⟨Metric.ball_subset_ball (by linarith [hR.2]) hz.1,
         Metric.ball_subset_ball (by linarith [hV₀.2, hR.2]) hz.2⟩).comp_clm_right hS₂ (projCLM n)).congr
      hS₂ fun z _ => projCLM_eq_proj n _
    have hm2 : ScaleSmoothOn 5 S₂ (cutoffNonlin p R n) :=
      ScaleSmoothOn.bilinear hS₂ (ContinuousLinearMap.lsmul ℝ ℝ) hcut_sm hproj_raw
    exact (ScaleSmoothOn.of_open_cover hS₁ hS₂ hm1 hm2).comp_clm_left (ContinuousLinearMap.id ℝ (X × X))
      (isOpen_univ.prod Metric.isOpen_ball) (hS₁.union hS₂) fun z hz => by
        by_cases h : 2 * R < ‖z.1‖
        · exact Or.inl ⟨h, hz.2⟩
        · exact Or.inr ⟨by change z.1 ∈ Metric.ball 0 (3 * R); rw [Metric.mem_ball, dist_zero_right]; linarith [hR.1], hz.2⟩
  · by_cases hu : 2 * R < ‖u‖
    · have h0 : (fun v' => cutoffNonlin p R n (u, v')) = fun _ => (0 : X) := funext fun v' => by
        simp [cutoffNonlin, cutoffX_eq_zero_of_ge hR.1 hu.le]
      rw [h0, fderiv_const_apply]; simp; exact mul_nonneg (by positivity) hR.1.le
    · have hu_le : ‖u‖ ≤ 2 * R := not_lt.mp hu
      have hmem : (u, v) ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max) :=
        ⟨by simpa [Metric.mem_ball, dist_zero_right] using (by linarith [hR.1, hR.2] : ‖u‖ < 3 * R_max),
         by simpa [Metric.mem_ball, dist_zero_right] using (by linarith [hR.1, hR.2] : ‖v‖ < 3 * R_max)⟩
      have hd := (hraw_sm.contDiffOn_one.differentiableOn one_ne_zero (u, v) hmem).differentiableAt
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem)
      have hraw_d : HasFDerivAt (fun v' : X => rawNonlin p u v')
          ((fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (u, v)).comp (ContinuousLinearMap.inr ℝ X X)) v :=
        HasFDerivAt.comp (g := fun z : X × X => rawNonlin p z.1 z.2)
          (f := fun v' : X => (u, v')) v hd.hasFDerivAt
          ((hasFDerivAt_const u v).prodMk (hasFDerivAt_id v))
      have hfull : HasFDerivAt (fun v' : X => cutoffNonlin p R n (u, v'))
          (cutoffX R u • ((projCLM n).comp ((fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (u, v)).comp
            (ContinuousLinearMap.inr ℝ X X)))) v :=
        (((projCLM n).hasFDerivAt.comp v hraw_d).const_smul (cutoffX R u)).congr_of_eventuallyEq
          (Eventually.of_forall fun v' => by simp [cutoffNonlin, projCLM_eq_proj])
      rw [hfull.fderiv, norm_smul, Real.norm_of_nonneg (cutoffX_nonneg R u)]
      have hnp : ‖projCLM n‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
        rw [one_mul, projCLM_eq_proj]; exact norm_proj_le n w
      have hni : ‖ContinuousLinearMap.inr ℝ X X‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp [Prod.norm_def]
      calc cutoffX R u * ‖(projCLM n).comp ((fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (u, v)).comp
              (ContinuousLinearMap.inr ℝ X X))‖
          ≤ 1 * (‖projCLM n‖ * (‖fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (u, v)‖ *
              ‖ContinuousLinearMap.inr ℝ X X‖)) :=
            mul_le_mul (cutoffX_le_one R u)
              ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)))
              (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * (((M2 + 1) * max ‖u‖ ‖v‖) * 1)) := by
            gcongr; exact hD_lin u v (by linarith [hR.1, hR.2]) (by linarith [hR.1, hR.2])
        _ ≤ 2 * (M2 + 1) * R := by
            have hm : max ‖u‖ ‖v‖ ≤ 2 * R := max_le hu_le (by linarith [hR.1]); nlinarith
        _ ≤ C₁ * R := by
            have h0 : 0 ≤ 4 * C_cut * C_rc * (C_r * (2 * C_sob) ^ 2 + 8 * C_r * C_sob * C_wd) := by positivity
            nlinarith [hR.1]

/-- Rank-independent `ScaleSmoothOn 5` and linear derivative bound for `rawNonlin`. -/
theorem exists_rawNonlin_uniform_bounds {p : Model} (ha : admissible p) :
    ∃ R_max > (0 : ℝ), ∃ M : ℝ, 0 ≤ M ∧
      (∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max → safe p 0 u v) ∧
      ScaleSmoothOn 5 (Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max))
        (fun z : X × X => rawNonlin p z.1 z.2) ∧
      (∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max →
        ‖fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (u, v)‖ ≤ M * max ‖u‖ ‖v‖) := by
  have hL : 0 < p.L := ha.1
  obtain ⟨R_reg, hR_reg, C_r, hC_r, hreg_ball, hr0_ball⟩ := exists_regular_ball ha
  obtain ⟨C_sob, hC_sob, hsob_bd⟩ := norm_pairValueCLM_le p hL
  set R_max := R_reg / (12 * C_sob)
  have hR_max : 0 < R_max := by positivity
  have hsob_half : ∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max →
      ∀ t : domK p, (value p u t.val, value p v t.val) ∈ Metric.closedBall (0 : ℝ × ℝ) (R_reg / 2) := by
    intro u v hu hv t; rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := (ContinuousMap.norm_coe_le_norm (pairValueCLM p hL (u, v)) t).trans (hsob_bd u v)
    have hm : max ‖u‖ ‖v‖ ≤ 3 * R_max := max_le hu.le hv.le
    calc _ ≤ C_sob * (3 * R_max) := h1.trans (by gcongr)
      _ = R_reg / 4 := by simp only [R_max]; field_simp [hC_sob.ne']; ring
      _ ≤ R_reg / 2 := by linarith
  have hsob_lt : ∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max →
      ∀ t : domK p, (value p u t.val, value p v t.val) ∈ Metric.ball (0 : ℝ × ℝ) R_reg :=
    fun u v hu hv t => Metric.closedBall_subset_ball (by linarith) (hsob_half u v hu hv t)
  have hraw_sm := scaleSmoothOn_rawNonlin hL (by positivity) (fun uv huv => (hr0_ball uv huv).1)
    hsob_half hsob_lt 5
  set C_rc := ‖reconCLM p hL‖ + 1
  set C_wd := ‖weakDerivCLM p hL‖ + 1
  have hraw_q : ∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max →
      ‖rawNonlin p u v‖ ≤ C_rc * (C_r * (C_sob * max ‖u‖ ‖v‖) ^ 2 +
        2 * C_r * (C_sob * max ‖u‖ ‖v‖) * (C_wd * max ‖u‖ ‖v‖)) :=
    fun u v hu hv => norm_rawNonlin_quad_le hL hC_r hC_sob hr0_ball hsob_bd (hsob_lt u v hu hv)
  obtain ⟨M2, hM2, hraw_D2⟩ := hraw_sm.2.2.2.1
  have hfd0 := fderiv_rawNonlin_zero hL (by positivity : 0 < 3 * R_max)
    (by positivity : 0 ≤ C_rc * (C_r * C_sob ^ 2 + 2 * C_r * C_sob * C_wd))
    ((hraw_sm.contDiffOn_one.differentiableOn one_ne_zero (0, 0)
      ⟨Metric.mem_ball_self (by positivity : 0 < 3 * R_max),
       Metric.mem_ball_self (by positivity : 0 < 3 * R_max)⟩).differentiableAt
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self (by positivity : 0 < 3 * R_max),
         Metric.mem_ball_self (by positivity : 0 < 3 * R_max)⟩))
    (fun z hz => by
      have hz' : max ‖z.1‖ ‖z.2‖ < 3 * R_max := by rwa [Prod.norm_def] at hz
      have h := hraw_q z.1 z.2 (lt_of_le_of_lt (le_max_left _ _) hz') (lt_of_le_of_lt (le_max_right _ _) hz')
      rw [Prod.norm_def]; exact h.trans_eq (by ring))
  refine ⟨R_max, hR_max, M2 + 1, by linarith, fun u v hu hv => safe_of_regular_range hL fun x hx =>
    hreg_ball _ (by
      have hp := hsob_half u v hu hv ⟨x, hx⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hp ⊢
      rw [Prod.norm_def] at hp
      exact show max ‖value p u x‖ (max ‖value p v x‖ ‖(0 : ℝ)‖) ≤ R_reg by
        rw [norm_zero, max_eq_left (norm_nonneg _)]; linarith),
    hraw_sm, fun u v hu hv => ?_⟩
  have hmem : (u, v) ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max) :=
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using hu,
     by simpa [Metric.mem_ball, dist_zero_right] using hv⟩
  have h0m : ((0 : X), (0 : X)) ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max) :=
    ⟨Metric.mem_ball_self (by positivity : 0 < 3 * R_max),
     Metric.mem_ball_self (by positivity : 0 < 3 * R_max)⟩
  have hlip := norm_fderiv_diff_le_of_second_bound ((convex_ball _ _).prod (convex_ball _ _)) hM2
    (fun z hz => (hraw_sm.2.2.2.2.contDiffOn_one.differentiableOn one_ne_zero z hz).differentiableAt
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hz))
    hraw_D2 h0m hmem
  rw [show (u, v) - ((0 : X), (0 : X)) = (u, v) from sub_zero _, hfd0, sub_zero, Prod.norm_def] at hlip
  exact hlip.trans (by gcongr; linarith)

/-- `rawNonlin` equals `F` at rank 0 plus `v` on its smooth domain. -/
theorem rawNonlin_eq_F0_add {p : Model} (hL : 0 < p.L) {u v : X}
    (huv_r : ∀ x ∈ domK p, regular p (value p u x, value p v x, 0)) :
    rawNonlin p u v = F p 0 0 u v + v := by
  have hR : 0 < ‖u‖ + 1 := by positivity
  have h := cutoffNonlin_eq_F_add_proj hL hR 0 (u := u) (v := v) (by linarith) huv_r
  simpa [cutoffNonlin, cutoffX_eq_one_of_le hR (by linarith : ‖u‖ ≤ ‖u‖ + 1), proj_zero] using h

end FoldExit.Geometry
