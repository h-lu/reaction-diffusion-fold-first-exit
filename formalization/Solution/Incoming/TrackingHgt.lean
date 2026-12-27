module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Geometry.BanachScale
public import Solution.Geometry.Graph
public import Solution.Geometry.FoldBounds
public import Solution.Geometry.FoldChart
public import Solution.Incoming.Elliptic
public import Solution.Incoming.CoupledPDE
public import Solution.Incoming.TrackingAv
import all Mathlib.Basic.Real.Basic

public section

/-! # Rank-Uniform Lipschitz Bound for `∂_a² hgt(a, z)`

Using the exact characterization `avg (F(u, v)) = 0` and `u = flat a + negLapInv (-F(u, v))`
along `v = flat (g.hgt a z) + z`, `u = g.U a v`, we differentiate twice in `a` and invert
the linear system `DF(q)(w, flat h) = r` via `linFix` on a small rank-uniform ball around
`(0, 0, 0)` where `‖D_u F‖ ≤ μ₁ / 16` and `‖D_v F (flat 1) - flat (-1)‖ ≤ 1 / 4`.
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff NNReal

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

/-! ### 1. Contractive linear solver for `DF(q)(w, flat h) = r` with `avg w = 0` -/

private def hgtLinOp {p : Model} (hL : 0 < p.L) (Fu : X →L[ℝ] X) (Fv1 : X) : X →L[ℝ] X :=
  -((negLapInv p hL).comp (Fu - ((avg Fv1)⁻¹ • (avgCLM.comp Fu)).smulRight (Fv1 - flat (-1))))

private lemma norm_hgtLinOp_le {p : Model} (hL : 0 < p.L) {Fu : X →L[ℝ] X} {Fv1 : X}
    (hFu_bd : ‖Fu‖ ≤ μ p 1 / 16) (hFv1_bd : ‖Fv1 - flat (-1)‖ ≤ 1 / 4) :
    ‖hgtLinOp hL Fu Fv1‖ ≤ 1 / 2 ∧ 3 / 4 ≤ |avg Fv1| := by
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hav : |avg Fv1 + 1| ≤ 1 / 4 := by
    have := lp.norm_apply_le_norm (by simp) (Fv1 - flat (-1)) 0
    have h0 : (Fv1 - flat (-1)) 0 = avg Fv1 + 1 := by
      simp [avg, flat_apply]
    rw [h0] at this; exact this.trans hFv1_bd
  have hge : 3 / 4 ≤ |avg Fv1| := by
    have := (abs_le.mp hav).2
    rw [abs_of_neg (by linarith only [this] : avg Fv1 < 0)]; linarith only [this]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_, hge⟩
  dsimp only [hgtLinOp]; rw [neg_apply, norm_neg, ContinuousLinearMap.comp_apply]
  refine ((negLapInv p hL).le_opNorm _).trans ?_
  have hS : ‖(Fu - ((avg Fv1)⁻¹ • (avgCLM.comp Fu)).smulRight (Fv1 - flat (-1))) y‖ ≤
      (μ p 1 / 12) * ‖y‖ := by
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    have h1 : ‖Fu y‖ ≤ (μ p 1 / 16) * ‖y‖ :=
      (Fu.le_opNorm y).trans (mul_le_mul_of_nonneg_right hFu_bd (norm_nonneg y))
    have h2 : |(avg Fv1)⁻¹ * avgCLM (Fu y)| * ‖Fv1 - flat (-1)‖ ≤
        (1 / 3 : ℝ) * ((μ p 1 / 16) * ‖y‖) := by
      rw [abs_mul, abs_inv]
      have ha : |avgCLM (Fu y)| ≤ (μ p 1 / 16) * ‖y‖ :=
        (lp.norm_apply_le_norm (by simp) (Fu y) 0).trans h1
      have hinv : |avg Fv1|⁻¹ ≤ 4 / 3 := by
        calc |avg Fv1|⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hge
          _ = 4 / 3 := by norm_num
      have hmul := mul_le_mul (mul_le_mul hinv ha (abs_nonneg _) (by norm_num))
        hFv1_bd (norm_nonneg _) (by positivity)
      linarith only [hmul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith only [h1, h2]
  exact (mul_le_mul (norm_negLapInv_le hL) hS (norm_nonneg _) (by positivity)).trans
    (by
      have heq : (μ p 1)⁻¹ * (μ p 1 / 12 * ‖y‖) = (1 / 12 : ℝ) * ‖y‖ := by field_simp [hμ1.ne']
      rw [heq]; linarith only [norm_nonneg y])

private lemma hgt_solve_rep {p : Model} (hL : 0 < p.L) {Fu : X →L[ℝ] X} {Fv1 r w : X} {h : ℝ}
    (hw_avg : avg w = 0)
    (hFu_bd : ‖Fu‖ ≤ μ p 1 / 16) (hFv1_bd : ‖Fv1 - flat (-1)‖ ≤ 1 / 4)
    (havg_r : avg (Fu w + h • Fv1) = avg r)
    (hlap_w : lap p w (-(Fu w + h • Fv1 - r))) :
    let A := hgtLinOp hL Fu Fv1
    let hA := (norm_hgtLinOp_le hL hFu_bd hFv1_bd).1
    let rhs := negLapInv p hL (r - (avg r / avg Fv1) • (Fv1 - flat (-1)))
    h = (avg r - avg (Fu w)) / avg Fv1 ∧
    w = linFix A hA rhs ∧
    ‖w‖ ≤ 2 * (μ p 1)⁻¹ * ((1 + 1 / 3 : ℝ) * ‖r‖) ∧
    |h| ≤ (4 / 3 : ℝ) * (‖r‖ + (μ p 1 / 16) * ‖w‖) := by
  intro A hA rhs
  have hge := (norm_hgtLinOp_le hL hFu_bd hFv1_bd).2
  have hFv1_ne : avg Fv1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hge; norm_num at hge
  have havg_eq : avg (Fu w) + h * avg Fv1 = avg r := by
    have : avg (Fu w + h • Fv1) = avg (Fu w) + h * avg Fv1 := by
      change avgCLM (Fu w + h • Fv1) = avgCLM (Fu w) + h * avgCLM Fv1
      rw [map_add, map_smul, smul_eq_mul]
    linarith only [havg_r, this]
  have hh_eq : h = (avg r - avg (Fu w)) / avg Fv1 := by
    rw [eq_div_iff hFv1_ne]; linarith only [havg_eq]
  have hfix : w = A w + rhs := by
    have hw_nl := eq_negLapInv_of_lap hL hw_avg hlap_w
    have hkill : negLapInv p hL (flat (-1)) = 0 := by
      ext j; rw [negLapInv_apply]; by_cases hj : j = 0 <;> simp [hj, flat_apply]
    have hflat_smul : ∀ c : ℝ, negLapInv p hL (c • flat (-1)) = 0 := fun c => by
      rw [map_smul, hkill, smul_zero]
    conv_lhs => rw [hw_nl]
    dsimp only [A, hgtLinOp, rhs]
    rw [neg_apply, ContinuousLinearMap.comp_apply, ← map_neg, ← map_add]
    have harg : -(Fu w + h • Fv1 - r) =
        (-((Fu - ((avg Fv1)⁻¹ • (avgCLM.comp Fu)).smulRight (Fv1 - flat (-1))) w) +
          (r - (avg r / avg Fv1) • (Fv1 - flat (-1)))) + (-h) • flat (-1) := by
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul]
      have hflat_eq : ((avg Fv1)⁻¹ * avgCLM (Fu w)) • (Fv1 - flat (-1)) -
          (avg r / avg Fv1) • (Fv1 - flat (-1)) = (-h) • (Fv1 - flat (-1)) := by
        rw [← sub_smul]; congr 1
        rw [hh_eq]; field_simp [hFv1_ne]; change avg (Fu w) - avg r = -(avg r - avg (Fu w)); ring
      calc -(Fu w + h • Fv1 - r)
          = -Fu w + r + (-h) • (Fv1 - flat (-1)) + (-h) • flat (-1) := by module
        _ = -Fu w + r + (((avg Fv1)⁻¹ * avgCLM (Fu w)) • (Fv1 - flat (-1)) -
              (avg r / avg Fv1) • (Fv1 - flat (-1))) + (-h) • flat (-1) := by rw [hflat_eq]
        _ = _ := by
            ext j; simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_smul,
              Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [show negLapInv p hL (-(Fu w + h • Fv1 - r)) =
        negLapInv p hL ((-((Fu - ((avg Fv1)⁻¹ • (avgCLM.comp Fu)).smulRight (Fv1 - flat (-1))) w) +
          (r - (avg r / avg Fv1) • (Fv1 - flat (-1)))) + (-h) • flat (-1)) by rw [harg],
      map_add, hflat_smul, add_zero]
  have hw_eq : w = linFix A hA rhs := linFix_unique hA hfix
  have hμ1 := mu_pos hL one_pos
  have hinv_le : |avg Fv1|⁻¹ ≤ 4 / 3 := by
    calc |avg Fv1|⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hge
      _ = 4 / 3 := by norm_num
  have hrhs_bd : ‖rhs‖ ≤ (μ p 1)⁻¹ * ((1 + 1 / 3 : ℝ) * ‖r‖) := by
    refine ((negLapInv p hL).le_opNorm _).trans (mul_le_mul (norm_negLapInv_le hL) ?_ (norm_nonneg _) (by positivity))
    have h1 : ‖(avg r / avg Fv1) • (Fv1 - flat (-1))‖ ≤ (1 / 3 : ℝ) * ‖r‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div]
      have ha : |avg r| ≤ ‖r‖ := lp.norm_apply_le_norm (by simp) r 0
      have hmul := mul_le_mul (mul_le_mul ha hinv_le (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg r))
        hFv1_bd (norm_nonneg _) (by positivity)
      rw [div_eq_mul_inv]; linarith only [hmul]
    exact (norm_sub_le _ _).trans (by linarith only [h1])
  have hw_bd : ‖w‖ ≤ 2 * (μ p 1)⁻¹ * ((1 + 1 / 3 : ℝ) * ‖r‖) := by
    rw [hw_eq]; exact (norm_linFix_le A hA rhs).trans (by linarith only [hrhs_bd])
  have hh_bd : |h| ≤ (4 / 3 : ℝ) * (‖r‖ + (μ p 1 / 16) * ‖w‖) := by
    rw [hh_eq, abs_div, div_eq_mul_inv]
    have ha1 : |avg r| ≤ ‖r‖ := lp.norm_apply_le_norm (by simp) r 0
    have ha2 : |avg (Fu w)| ≤ (μ p 1 / 16) * ‖w‖ :=
      (lp.norm_apply_le_norm (by simp) _ 0).trans
        ((Fu.le_opNorm w).trans (mul_le_mul_of_nonneg_right hFu_bd (norm_nonneg w)))
    have hnum := (abs_sub _ _).trans (add_le_add ha1 ha2)
    have hmul := mul_le_mul hnum hinv_le (inv_nonneg.mpr (abs_nonneg _)) (by positivity)
    linarith only [hmul]
  exact ⟨hh_eq, hw_eq, hw_bd, hh_bd⟩

private lemma hgt_solve_lip {p : Model} (hL : 0 < p.L)
    {Fu₁ Fu₂ : X →L[ℝ] X} {Fv1₁ Fv1₂ r₁ r₂ w₁ w₂ : X} {h₁ h₂ : ℝ}
    (hw₁_avg : avg w₁ = 0) (hw₂_avg : avg w₂ = 0)
    (hFu₁ : ‖Fu₁‖ ≤ μ p 1 / 16) (_hFu₂ : ‖Fu₂‖ ≤ μ p 1 / 16)
    (hFv1₁ : ‖Fv1₁ - flat (-1)‖ ≤ 1 / 4) (_hFv1₂ : ‖Fv1₂ - flat (-1)‖ ≤ 1 / 4)
    (havg₁ : avg (Fu₁ w₁ + h₁ • Fv1₁) = avg r₁) (havg₂ : avg (Fu₂ w₂ + h₂ • Fv1₂) = avg r₂)
    (hlap₁ : lap p w₁ (-(Fu₁ w₁ + h₁ • Fv1₁ - r₁)))
    (hlap₂ : lap p w₂ (-(Fu₂ w₂ + h₂ • Fv1₂ - r₂))) :
    let K_w := 2 * (μ p 1)⁻¹
    let K_h := (4 / 3 : ℝ)
    ‖w₁ - w₂‖ ≤ K_w * (‖Fu₁ - Fu₂‖ * ‖w₂‖ + |h₂| * ‖Fv1₁ - Fv1₂‖ + ‖r₁ - r₂‖) +
      K_w * (1 / 3 : ℝ) * (‖Fu₁ - Fu₂‖ * ‖w₂‖ + |h₂| * ‖Fv1₁ - Fv1₂‖ + ‖r₁ - r₂‖) ∧
    |h₁ - h₂| ≤ K_h * (‖r₁ - r₂‖ + (μ p 1 / 16) * ‖w₁ - w₂‖ + ‖Fu₁ - Fu₂‖ * ‖w₂‖ + |h₂| * ‖Fv1₁ - Fv1₂‖) := by
  intro K_w K_h
  -- Subtract the two equations directly! `(w₁ - w₂, h₁ - h₂)` satisfies the SAME linear system
  -- with operator `(Fu₁, Fv1₁)` and residual `r_d = (r₁ - r₂) - (Fu₁ - Fu₂) w₂ - h₂ • (Fv1₁ - Fv1₂)`!
  set r_d := (r₁ - r₂) - (Fu₁ - Fu₂) w₂ - h₂ • (Fv1₁ - Fv1₂)
  have havg_d : avg (Fu₁ (w₁ - w₂) + (h₁ - h₂) • Fv1₁) = avg r_d := by
    have heq : Fu₁ (w₁ - w₂) + (h₁ - h₂) • Fv1₁ = (Fu₁ w₁ + h₁ • Fv1₁) - (Fu₂ w₂ + h₂ • Fv1₂) -
        ((Fu₁ - Fu₂) w₂ + h₂ • (Fv1₁ - Fv1₂)) := by
      rw [map_sub, sub_smul, sub_apply, smul_sub]; abel
    change avgCLM (Fu₁ (w₁ - w₂) + (h₁ - h₂) • Fv1₁) = avgCLM r_d
    have hr_eq : r_d = (r₁ - r₂) - ((Fu₁ - Fu₂) w₂ + h₂ • (Fv1₁ - Fv1₂)) := by dsimp only [r_d]; abel
    rw [heq, hr_eq, map_sub, map_sub, map_sub, map_sub]
    change (avg (Fu₁ w₁ + h₁ • Fv1₁) - avg (Fu₂ w₂ + h₂ • Fv1₂)) - _ = (avg r₁ - avg r₂) - _
    rw [havg₁, havg₂]
  have hlap_d : lap p (w₁ - w₂) (-(Fu₁ (w₁ - w₂) + (h₁ - h₂) • Fv1₁ - r_d)) := fun j => by
    have e1 := hlap₁ j; have e2 := hlap₂ j
    have heq : -(Fu₁ (w₁ - w₂) + (h₁ - h₂) • Fv1₁ - r_d) =
        -(Fu₁ w₁ + h₁ • Fv1₁ - r₁) - (-(Fu₂ w₂ + h₂ • Fv1₂ - r₂)) := by
      dsimp only [r_d]; rw [map_sub, sub_smul, sub_apply, smul_sub]; abel
    rw [heq]; simp only [lp.coeFn_sub, Pi.sub_apply] at e1 e2 ⊢; linarith only [e1, e2]
  have havg_wd : avg (w₁ - w₂) = 0 := by
    change avgCLM (w₁ - w₂) = 0; rw [map_sub]; change avg w₁ - avg w₂ = 0; rw [hw₁_avg, hw₂_avg, sub_self]
  obtain ⟨_, _, hw_bd, hh_bd⟩ := hgt_solve_rep hL havg_wd hFu₁ hFv1₁ havg_d hlap_d
  have hrd_bd : ‖r_d‖ ≤ ‖Fu₁ - Fu₂‖ * ‖w₂‖ + |h₂| * ‖Fv1₁ - Fv1₂‖ + ‖r₁ - r₂‖ := by
    dsimp only [r_d]
    have t1 : ‖(Fu₁ - Fu₂) w₂‖ ≤ ‖Fu₁ - Fu₂‖ * ‖w₂‖ := (Fu₁ - Fu₂).le_opNorm w₂
    have t2 : ‖h₂ • (Fv1₁ - Fv1₂)‖ = |h₂| * ‖Fv1₁ - Fv1₂‖ := by rw [norm_smul, Real.norm_eq_abs]
    have htri := (norm_sub_le ((r₁ - r₂) - (Fu₁ - Fu₂) w₂) (h₂ • (Fv1₁ - Fv1₂))).trans
      (add_le_add (norm_sub_le (r₁ - r₂) ((Fu₁ - Fu₂) w₂)) le_rfl)
    linarith only [htri, t1, t2]
  have hμ1 := mu_pos hL one_pos
  have hw_fin : ‖w₁ - w₂‖ ≤ K_w * (‖Fu₁ - Fu₂‖ * ‖w₂‖ + |h₂| * ‖Fv1₁ - Fv1₂‖ + ‖r₁ - r₂‖) +
      K_w * (1 / 3 : ℝ) * (‖Fu₁ - Fu₂‖ * ‖w₂‖ + |h₂| * ‖Fv1₁ - Fv1₂‖ + ‖r₁ - r₂‖) := by
    have := hw_bd.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hrd_bd (by norm_num : (0 : ℝ) ≤ 1 + 1 / 3)) (by positivity : 0 ≤ K_w))
    linarith only [this]
  have hh_fin : |h₁ - h₂| ≤ K_h * (‖r₁ - r₂‖ + (μ p 1 / 16) * ‖w₁ - w₂‖ + ‖Fu₁ - Fu₂‖ * ‖w₂‖ + |h₂| * ‖Fv1₁ - Fv1₂‖) := by
    have := hh_bd.trans (mul_le_mul_of_nonneg_left (add_le_add hrd_bd (le_refl ((μ p 1 / 16) * ‖w₁ - w₂‖)))
      (by norm_num : (0 : ℝ) ≤ K_h))
    linarith only [this]
  exact ⟨hw_fin, hh_fin⟩

/-! ### 2. `∂_v f(0, 0, 0) = -1` and rank-uniform Lipschitz bound for `∂_a² hgt(a, z)` -/

private lemma d2_f_zero_eq_neg_one {p : Model} (ha : admissible p) :
    fderiv ℝ p.f (0, 0, 0) (0, 1, 0) = -1 := by
  obtain ⟨_, _, C, _, hev⟩ := ha
  have hbd : ∀ᶠ t : ℝ in 𝓝 0, |p.H (0, t, 0)| ≤ C * |t| ^ 2 := by
    have ht : Tendsto (fun t : ℝ => ((0 : ℝ), t, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0, 0)) :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    exact (ht.eventually hev).mono fun t ht' => by simpa [sq_abs] using ht'.2 le_rfl
  have h0 : p.H (0, 0, 0) = 0 := by simpa [abs_nonpos_iff] using hbd.self_of_nhds
  have hder0 : HasDerivAt (fun t : ℝ => p.H (0, t, 0)) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht0 : Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => C * |t|) 0 := continuousAt_const.mul continuous_abs.continuousAt
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      rwa [abs_zero, mul_zero] at this
    refine squeeze_zero_norm' ?_ ht0
    filter_upwards [nhdsWithin_le_nhds hbd, self_mem_nhdsWithin] with t ht (hne : t ≠ 0)
    rw [Real.norm_eq_abs, zero_add, h0, sub_zero, smul_eq_mul, abs_mul, abs_inv]
    calc |t|⁻¹ * |p.H (0, t, 0)|
        ≤ |t|⁻¹ * (C * |t| ^ 2) := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (abs_nonneg t))
      _ = C * |t| := by have hta : |t| ≠ 0 := abs_ne_zero.mpr hne; field_simp [hta]
  have hf_d : HasFDerivAt p.f (fderiv ℝ p.f (0, 0, 0)) (0, 0, 0) :=
    ((contDiffAt_f_reaction hev.self_of_nhds.1.1).differentiableAt (by simp)).hasFDerivAt
  have hpair_d : HasDerivAt (fun t : ℝ => ((0 : ℝ), t, (0 : ℝ))) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  have hf_v : HasDerivAt (fun t : ℝ => p.f (0, t, 0)) (fderiv ℝ p.f (0, 0, 0) (0, 1, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((0 : ℝ), t, (0 : ℝ))) 0 hf_d hpair_d
  have hf_v' : HasDerivAt (fun t : ℝ => (0 : ℝ) ^ 2 - t + p.H (0, t, 0)) (-1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (0 : ℝ) ^ 2 - t) (-1) 0 :=
      ((hasDerivAt_const (0 : ℝ) ((0 : ℝ) ^ 2)).sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
    exact (h1.fun_add hder0).congr_deriv (by ring)
  exact hf_v.unique hf_v'

private lemma proj_F_zero_eq' (p : Model) (n : ℕ) (e : ℝ) (u v : X) :
    projCLM n (F p 0 e u v) = F p n e u v := by
  rw [projCLM_eq_proj]
  ext j; simp only [F, proj_apply]; by_cases h : n = 0 ∨ j < n <;> simp [h]

private lemma norm_projCLM_le'' (n : ℕ) : ‖projCLM n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [projCLM_eq_proj, one_mul]; exact norm_proj_le n x

private lemma exists_lip_bound_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ 1 f x₀) :
    ∃ r > (0 : ℝ), ∃ K > (0 : ℝ), ∃ M > (0 : ℝ),
      (∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ M) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, ‖f x - f y‖ ≤ K * ‖x - y‖) := by
  obtain ⟨K₀, s, hs, hlip⟩ := hf.exists_lipschitzOnWith
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.mp hs
  refine ⟨min r₁ 1, lt_min hr₁ one_pos, (K₀ : ℝ) + 1, by positivity,
    ‖f x₀‖ + (K₀ : ℝ) + 1, by positivity, ?_, ?_⟩
  · intro x hx
    have h1 : x ∈ s := hball (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))
    have h0 : x₀ ∈ s := mem_of_mem_nhds hs
    have hd := hlip.norm_sub_le h1 h0
    have hxd : ‖x - x₀‖ ≤ 1 := by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hx).le.trans (min_le_right _ _)
    calc ‖f x‖ = ‖f x₀ + (f x - f x₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖f x₀‖ + ‖f x - f x₀‖ := norm_add_le _ _
      _ ≤ ‖f x₀‖ + (K₀ : ℝ) * ‖x - x₀‖ := add_le_add le_rfl hd
      _ ≤ ‖f x₀‖ + (K₀ : ℝ) * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hxd K₀.coe_nonneg)
      _ ≤ ‖f x₀‖ + (K₀ : ℝ) + 1 := by linarith
  · intro x hx y hy
    have h1 : x ∈ s := hball (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))
    have h2 : y ∈ s := hball (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _))
    exact (hlip.norm_sub_le h1 h2).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private lemma hgt_curve_d12 {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {r_q r_D2 M₁ M₂ r_h2 : ℝ}
    (hM₂ : 0 < M₂)
    (hD2_bd : ∀ x ∈ Metric.ball ((0 : X), (0 : X)) r_D2, ‖fderiv ℝ (fderiv ℝ (fun q : X × X => F p 0 0 q.1 q.2)) x‖ ≤ M₂)
    (hball : ∀ ⦃y : X × X⦄, dist y (0, 0) < r_q →
      ‖(fderiv ℝ (fun q : X × X => F p 0 0 q.1 q.2) y).comp (ContinuousLinearMap.inl ℝ X X)‖ ≤ μ p 1 / 16 ∧
      ‖fderiv ℝ (fun q : X × X => F p 0 0 q.1 q.2) y (0, flat 1) - flat (-1)‖ ≤ 1 / 4 ∧
      ‖fderiv ℝ (fun q : X × X => F p 0 0 q.1 q.2) y‖ ≤ M₁ ∧
      DifferentiableAt ℝ (fderiv ℝ (fun q : X × X => F p 0 0 q.1 q.2)) y ∧
      y ∈ Metric.ball ((0 : X), (0 : X)) r_D2)
    (hmem : ∀ (a : ℝ) (z : X), |a| < r_h2 → proj n z = z → avg z = 0 → ‖z‖ < r_h2 →
      let g := buildChart fc n; let v := flat (g.hgt a z) + z; let u := g.U a v;
      |a| < fc.A_c ∧ ‖z‖ < fc.Z_c ∧ inside n g v ∧
      ‖u‖ < r_q ∧ ‖v‖ < r_q ∧ dist (u, v) (0, 0) < r_q ∧
      |a| < fc.fb.gp.A_g ∧ ‖v‖ < fc.fb.gp.V_g)
    (hFuP_bd : ∀ q : X × X, dist q (0, 0) < r_q →
      ‖(projCLM n).comp ((fderiv ℝ (fun q : X × X => F p 0 0 q.1 q.2) q).comp (ContinuousLinearMap.inl ℝ X X))‖ ≤ μ p 1 / 16)
    (hFv1P_bd : ∀ q : X × X, dist q (0, 0) < r_q →
      ‖projCLM n (fderiv ℝ (fun q : X × X => F p 0 0 q.1 q.2) q (0, flat 1)) - flat (-1)‖ ≤ 1 / 4)
    (a : ℝ) (z : X) (ha : |a| < r_h2) (hzp : proj n z = z) (hz0 : avg z = 0) (hz : ‖z‖ < r_h2) :
    let g := buildChart fc n
    let F0 : X × X → X := fun q => F p 0 0 q.1 q.2
    let DF0 := fun q => fderiv ℝ F0 q
    let D2F0 := fun q => fderiv ℝ DF0 q
    let FuP := fun q => (projCLM n).comp ((DF0 q).comp (ContinuousLinearMap.inl ℝ X X))
    let Fv1P := fun q => projCLM n (DF0 q (0, flat 1))
    let B_w1 := 2 * (μ p 1)⁻¹ * ((1 + 1 / 3 : ℝ) * (μ p 1 / 16))
    let B_h1 := (4 / 3 : ℝ) * (μ p 1 / 16 + (μ p 1 / 16) * B_w1)
    let B_q1 := max (1 + B_w1) B_h1
    let B_r2 := M₂ * B_q1 ^ 2
    let B_w2 := 2 * (μ p 1)⁻¹ * ((1 + 1 / 3 : ℝ) * B_r2)
    let B_h2 := (4 / 3 : ℝ) * (B_r2 + (μ p 1 / 16) * B_w2)
    let γh : ℝ → ℝ := fun b => g.hgt b z
    let γv : ℝ → X := fun b => flat (γh b) + z
    let γu : ℝ → X := fun b => g.U b (γv b)
    let q₀ := (γu a, γv a)
    let w₁ := deriv (fun b => Q (γu b)) a
    let h₁ := deriv γh a
    let w₂ := iteratedDeriv 2 (fun b => Q (γu b)) a
    let h₂ := iteratedDeriv 2 γh a
    let q₁ := (flat 1 + w₁, flat h₁)
    let r₁ := -FuP q₀ (flat 1)
    let r₂ := -projCLM n (D2F0 q₀ q₁ q₁)
    avg w₁ = 0 ∧ avg w₂ = 0 ∧
    avg (FuP q₀ w₁ + h₁ • Fv1P q₀) = avg r₁ ∧
    lap p w₁ (-(FuP q₀ w₁ + h₁ • Fv1P q₀ - r₁)) ∧
    avg (FuP q₀ w₂ + h₂ • Fv1P q₀) = avg r₂ ∧
    lap p w₂ (-(FuP q₀ w₂ + h₂ • Fv1P q₀ - r₂)) ∧
    ‖w₁‖ ≤ B_w1 ∧ |h₁| ≤ B_h1 ∧ ‖q₁‖ ≤ B_q1 ∧
    ‖w₂‖ ≤ B_w2 ∧ |h₂| ≤ B_h2 := by
  let hL := fc.fb.hL; let gp := fc.fb.gp; let g := buildChart fc n
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  let F0 : X × X → X := fun q => F p 0 0 q.1 q.2
  let DF0 := fun q => fderiv ℝ F0 q
  let D2F0 := fun q => fderiv ℝ DF0 q
  let FuP := fun q => (projCLM n).comp ((DF0 q).comp (ContinuousLinearMap.inl ℝ X X))
  let Fv1P := fun q => projCLM n (DF0 q (0, flat 1))
  let B_w1 := 2 * (μ p 1)⁻¹ * ((1 + 1 / 3 : ℝ) * (μ p 1 / 16))
  let B_h1 := (4 / 3 : ℝ) * (μ p 1 / 16 + (μ p 1 / 16) * B_w1)
  let B_q1 := max (1 + B_w1) B_h1
  let B_r2 := M₂ * B_q1 ^ 2
  let B_w2 := 2 * (μ p 1)⁻¹ * ((1 + 1 / 3 : ℝ) * B_r2)
  let B_h2 := (4 / 3 : ℝ) * (B_r2 + (μ p 1 / 16) * B_w2)
  intro _ _ _ _ _ _ _ _ _ _ _ _ γh γv γu q₀ w₁ h₁ w₂ h₂ q₁ r₁ r₂
  obtain ⟨ha_A, hz_Z, hV_in, hu_rq, hv_rq, hq_rq, ha_gp, hv_gp⟩ := hmem a z ha hzp hz0 hz
  have hch := chartOK_buildChart fc n (B := ⟨0, 0, 0, 0⟩) (by simpa using fc.hA_pos) fc.hV_pos
  have hmc := hch.2.2.2.2.2.1 z hzp hz0 hz_Z
  have hγh_cd : ContDiffAt ℝ 2 γh a :=
    (ContDiffAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun b : ℝ => (b, z)) a
      (chart_hgt_contDiffAt fc n (by linarith only [ha_A, fc.hA_eq, fc.fb.hA₀_pos]) hz_Z)
      (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num)
  have hγv_cd : ContDiffAt ℝ 2 γv a :=
    (Geometry.flatCLM.contDiff.contDiffAt.comp a hγh_cd).add contDiffAt_const
  have hγu_cd : ContDiffAt ℝ 2 γu a :=
    ContDiffAt.comp (g := fun q : ℝ × X => g.U q.1 q.2) (f := fun b : ℝ => (b, γv b)) a
      ((contDiffAt_graphU_five fc.fb.hL gp n a (lt_of_lt_of_le hv_gp gp.hV_le_R)).of_le (by norm_num))
      (contDiffAt_id.prodMk hγv_cd)
  have hγQ_cd : ContDiffAt ℝ 2 (fun b => Q (γu b)) a := by
    have heq : (fun b => Q (γu b)) = fun b => QCLM (γu b) := funext fun b => (QCLM_eq_Q _).symm
    exact heq ▸ QCLM.contDiff.contDiffAt.comp a hγu_cd
  have hγ_cd : ContDiffAt ℝ 2 (fun b => (γu b, γv b)) a := hγu_cd.prodMk hγv_cd
  have hF0_q_cd : ContDiffAt ℝ 2 F0 q₀ :=
    (ContDiffAt.comp (g := fun y : ℝ × X × X => F p 0 y.1 y.2.1 y.2.2)
      (f := fun q : X × X => ((0 : ℝ), q.1, q.2)) q₀
      (contDiffAt_F hL 0 (safe_graphU hL gp n ha_gp hv_gp))
      ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)).of_le (by norm_num)
  have hF_comp_cd : ContDiffAt ℝ 2 (fun b => projCLM n (F0 (γu b, γv b))) a :=
    (projCLM n).contDiff.contDiffAt.comp a (ContDiffAt.comp (g := F0) (f := fun b => (γu b, γv b)) a hF0_q_cd hγ_cd)
  -- Ev identities on `𝓝 a`:
  have hev_id : ∀ᶠ b in 𝓝 a,
      avg (projCLM n (F0 (γu b, γv b))) = 0 ∧
      lap p (γu b) (-projCLM n (F0 (γu b, γv b))) ∧
      avg (γu b) = b := by
    filter_upwards [(continuous_abs.continuousAt (x := a)).eventually (gt_mem_nhds ha_A)] with b hb
    have hsb := hmc.2.2.2 b hb
    have hinv := invariantAt_of_fluct_eq hL gp n g rfl
      (lt_of_lt_of_le (by linarith only [hb, fc.hA_eq, fc.fb.hA₀_pos] : |b| < fc.fb.A₀) fc.fb.hA₀_le)
      (lt_of_lt_of_le (by have h1 : ‖γv b‖ < fc.V_c := hsb.1.2.1; linarith only [h1, fc.hV_eq, fc.fb.hV₀_pos] : ‖γv b‖ < fc.fb.V₀) fc.fb.hV₀_le)
    have hsp0 : speed p n g b (γv b) = 0 := hsb.2.1
    have heqF : projCLM n (F0 (γu b, γv b)) = F p n 0 (γu b) (γv b) := proj_F_zero_eq' p n 0 _ _
    refine ⟨heqF ▸ hsp0, ?_, hinv.1⟩
    intro j; have hlj := hinv.2.2.2.2.2 j
    rw [show avg (F p n 0 (γu b) (γv b)) = 0 from hsp0, zero_smul, zero_sub] at hlj
    rwa [heqF]
  have hγu_split : ∀ᶠ b in 𝓝 a, γu b = flat b + Q (γu b) :=
    hev_id.mono fun b hb => by
      ext j; simp only [lp.coeFn_add, Pi.add_apply, Q_apply, flat_apply]
      by_cases hj : j = 0
      · subst hj; simp only [↓reduceIte, add_zero]; exact hb.2.2
      · simp [hj]
  have hγu_d1 : HasDerivAt γu (flat 1 + w₁) a := by
    have h1 : HasDerivAt (fun b => flat b + Q (γu b)) (flat 1 + w₁) a :=
      (Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_id a)).add
        (hγQ_cd.differentiableAt (by norm_num)).hasDerivAt
    exact h1.congr_of_eventuallyEq hγu_split
  have hγv_d1 : HasDerivAt γv (flat h₁) a :=
    (Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt a (hγh_cd.differentiableAt (by norm_num)).hasDerivAt).add_const z
  have hγ_d1 : HasDerivAt (fun b => (γu b, γv b)) q₁ a := hγu_d1.prodMk hγv_d1
  have hF_d1 : HasDerivAt (fun b => projCLM n (F0 (γu b, γv b))) (FuP q₀ w₁ + h₁ • Fv1P q₀ + FuP q₀ (flat 1)) a := by
    have h1 := ((projCLM n).hasFDerivAt.comp q₀ (hF0_q_cd.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt a hγ_d1
    refine h1.congr_deriv ?_
    have hsp : q₁ = (flat 1, (0 : X)) + (w₁, (0 : X)) + h₁ • ((0 : X), flat 1) := by
      ext j
      · simp [q₁]
      · simp only [q₁, Prod.snd_add, Prod.smul_snd, lp.coeFn_add, lp.coeFn_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, lp.coeFn_zero, Pi.zero_apply, flat_apply]
        by_cases hj : j = 0 <;> simp [hj]
    rw [ContinuousLinearMap.comp_apply, hsp, map_add, map_add, map_smul, map_add, map_add, map_smul]
    change FuP q₀ (flat 1) + FuP q₀ w₁ + h₁ • Fv1P q₀ = _; abel
  have havg_w1 : avg w₁ = 0 := by
    have h := (avgCLM.hasFDerivAt.comp_hasDerivAt a (hγQ_cd.differentiableAt (by norm_num)).hasDerivAt).deriv
    have hc : (avgCLM ∘ fun b => Q (γu b)) = fun _ => 0 :=
      funext fun b => by change avg (Q (γu b)) = 0; simp [Q, avg, flat_apply]
    rw [hc, deriv_const] at h; exact h.symm
  have havg_1 : avg (FuP q₀ w₁ + h₁ • Fv1P q₀) = avg r₁ := by
    have hd0 := ((avgCLM.hasFDerivAt.comp_hasDerivAt a hF_d1).congr_of_eventuallyEq
      (hev_id.mono fun _ hb => hb.1.symm)).unique (hasDerivAt_const a 0)
    change avgCLM (FuP q₀ w₁ + h₁ • Fv1P q₀ + FuP q₀ (flat 1)) = 0 at hd0
    rw [map_add] at hd0
    change avg (FuP q₀ w₁ + h₁ • Fv1P q₀) + avg (FuP q₀ (flat 1)) = 0 at hd0
    have hr : avg r₁ = -avg (FuP q₀ (flat 1)) := map_neg avgCLM _
    linarith only [hd0, hr]
  have hlap_1 : lap p w₁ (-(FuP q₀ w₁ + h₁ • Fv1P q₀ - r₁)) := fun j => by
    have hlhs := ((coordCLM j).hasFDerivAt.comp_hasDerivAt a hF_d1).neg
    have hrhs := ((coordCLM j).hasFDerivAt.comp_hasDerivAt a
      (hγQ_cd.differentiableAt (by norm_num)).hasDerivAt).const_mul (-μ p j)
    have hev_j : (fun b => -projCLM n (F0 (γu b, γv b)) j) =ᶠ[𝓝 a] fun b => -μ p j * Q (γu b) j :=
      hev_id.mono fun b hb => by
        have hj := hb.2.1 j
        change -projCLM n (F0 (γu b, γv b)) j = -μ p j * γu b j at hj
        by_cases h0 : j = 0
        · subst h0; simp only [mu_zero, neg_zero, zero_mul, Q_apply, ↓reduceIte]
          rw [show -projCLM n (F0 (γu b, γv b)) 0 = -(avg (projCLM n (F0 (γu b, γv b)))) from rfl, hb.1, neg_zero]
        · simpa only [Q_apply, h0, ↓reduceIte] using hj
    have heq := (hlhs.congr_of_eventuallyEq hev_j.symm).unique hrhs
    change -(FuP q₀ w₁ + h₁ • Fv1P q₀ + FuP q₀ (flat 1)) j = -μ p j * w₁ j at heq
    rwa [show FuP q₀ w₁ + h₁ • Fv1P q₀ - r₁ = FuP q₀ w₁ + h₁ • Fv1P q₀ + FuP q₀ (flat 1) by dsimp only [r₁]; abel]
  -- Second derivative at `a`:
  have hγu_d2 : HasDerivAt (fun b => deriv γu b) w₂ a := by
    have h1 : HasDerivAt (fun b => flat 1 + deriv (fun s => Q (γu s)) b) w₂ a := by
      have hcd1 : ContDiffAt ℝ 1 (deriv (fun s => Q (γu s))) a :=
        (hγQ_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
      have hd2 : HasDerivAt (deriv (fun s => Q (γu s))) w₂ a := by
        change HasDerivAt (deriv (fun s => Q (γu s))) (iteratedDeriv 2 (fun s => Q (γu s)) a) a
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
        exact (hcd1.differentiableAt (by norm_num)).hasDerivAt
      exact hd2.const_add (flat 1)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(hγQ_cd.eventually (by simp)), (hγu_split.eventually_nhds)] with b hbQ hbs
    exact ((Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt b (hasDerivAt_id b)).add
      (hbQ.differentiableAt (by norm_num)).hasDerivAt).congr_of_eventuallyEq hbs |>.deriv
  have hγv_d2 : HasDerivAt (fun b => deriv γv b) (flat h₂) a := by
    have hcd1 : ContDiffAt ℝ 1 (deriv γh) a :=
      (hγh_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    have hd2 : HasDerivAt (deriv γh) h₂ a := by
      change HasDerivAt (deriv γh) (iteratedDeriv 2 γh a) a
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
      exact (hcd1.differentiableAt (by norm_num)).hasDerivAt
    refine (Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt a hd2).congr_of_eventuallyEq ?_
    filter_upwards [hγh_cd.eventually (by simp)] with b hbh
    exact ((Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt b
      (hbh.differentiableAt (by norm_num)).hasDerivAt).add_const z).deriv
  have hγ_d2 : HasDerivAt (fun b => (deriv γu b, deriv γv b)) (w₂, flat h₂) a := hγu_d2.prodMk hγv_d2
  have hDF_d : HasDerivAt (fun b => DF0 (γu b, γv b)) (D2F0 q₀ q₁) a :=
    HasFDerivAt.comp_hasDerivAt (f := fun b => (γu b, γv b)) a (hball hq_rq).2.2.2.1.hasFDerivAt hγ_d1
  have hF_d2 : HasDerivAt (fun b => deriv (fun s => projCLM n (F0 (γu s, γv s))) b)
      (FuP q₀ w₂ + h₂ • Fv1P q₀ + projCLM n (D2F0 q₀ q₁ q₁)) a := by
    have h1 : HasDerivAt (fun b => projCLM n (DF0 (γu b, γv b) (deriv γu b, deriv γv b)))
        (projCLM n (D2F0 q₀ q₁ q₁ + DF0 q₀ (w₂, flat h₂))) a := by
      have happ := hDF_d.clm_apply hγ_d2
      have hq1 : (deriv γu a, deriv γv a) = q₁ := by rw [hγu_d1.deriv, hγv_d1.deriv]
      rw [hq1] at happ
      exact (projCLM n).hasFDerivAt.comp_hasDerivAt a happ
    have hrew : projCLM n (D2F0 q₀ q₁ q₁ + DF0 q₀ (w₂, flat h₂)) =
        FuP q₀ w₂ + h₂ • Fv1P q₀ + projCLM n (D2F0 q₀ q₁ q₁) := by
      have hsp : (w₂, flat h₂) = (w₂, (0 : X)) + h₂ • ((0 : X), flat 1) := by
        ext j
        · simp
        · simp only [Prod.snd_add, Prod.smul_snd, lp.coeFn_add, lp.coeFn_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, lp.coeFn_zero, Pi.zero_apply, flat_apply]
          by_cases hj : j = 0 <;> simp [hj]
      rw [map_add, hsp, map_add (DF0 q₀), map_smul (DF0 q₀), map_add (projCLM n), map_smul (projCLM n)]
      change projCLM n (D2F0 q₀ q₁ q₁) + (FuP q₀ w₂ + h₂ • Fv1P q₀) =
        FuP q₀ w₂ + h₂ • Fv1P q₀ + projCLM n (D2F0 q₀ q₁ q₁); abel
    refine (h1.congr_deriv hrew).congr_of_eventuallyEq ?_
    filter_upwards [(hγ_cd.eventually (by simp)),
      (hγ_cd.continuousAt.eventually (hF0_q_cd.eventually (by simp)))] with b hgb hFb
    have hg_d := (hgb.differentiableAt (by norm_num)).hasDerivAt
    have hf_d := ((projCLM n).hasFDerivAt.comp _ (hFb.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt b hg_d
    have hq_d : deriv (fun s => (γu s, γv s)) b = (deriv γu b, deriv γv b) := by
      have hu_d : HasDerivAt γu (deriv γu b) b :=
        have h := (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt b hg_d
        h.deriv ▸ h
      have hv_d : HasDerivAt γv (deriv γv b) b :=
        have h := (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt b hg_d
        h.deriv ▸ h
      exact hg_d.unique (hu_d.prodMk hv_d) ▸ (hu_d.prodMk hv_d).deriv
    exact hf_d.deriv.symm ▸ by change projCLM n (DF0 (γu b, γv b) (deriv (fun s => (γu s, γv s)) b)) = _; rw [hq_d]
  have havg_w2 : avg w₂ = 0 := by
    have hcd1 : ContDiffAt ℝ 1 (deriv (fun s => Q (γu s))) a :=
      (hγQ_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    have hd2 : HasDerivAt (deriv (fun s => Q (γu s))) w₂ a := by
      change HasDerivAt _ (iteratedDeriv 2 (fun s => Q (γu s)) a) a
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
      exact (hcd1.differentiableAt (by norm_num)).hasDerivAt
    have h := (avgCLM.hasFDerivAt.comp_hasDerivAt a hd2).deriv
    have hc : (avgCLM ∘ deriv (fun s => Q (γu s))) =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
      filter_upwards [hγQ_cd.eventually (by simp)] with b hb
      have h1 := (avgCLM.hasFDerivAt.comp_hasDerivAt b (hb.differentiableAt (by norm_num)).hasDerivAt).deriv
      have h0 : (avgCLM ∘ fun s => Q (γu s)) = fun _ => 0 :=
        funext fun s => by change avg (Q (γu s)) = 0; simp [Q, avg, flat_apply]
      rw [h0, deriv_const] at h1; exact h1.symm
    rw [hc.deriv_eq, deriv_const] at h; exact h.symm
  have hev_d1 : ∀ᶠ b in 𝓝 a,
      avg (deriv (fun s => projCLM n (F0 (γu s, γv s))) b) = 0 ∧
      lap p (deriv (fun s => Q (γu s)) b) (-deriv (fun s => projCLM n (F0 (γu s, γv s))) b) := by
    filter_upwards [hev_id.eventually_nhds, hF_comp_cd.eventually (by simp), hγQ_cd.eventually (by simp)] with b hb hFb hQb
    have hfd := (hFb.differentiableAt (by norm_num)).hasDerivAt
    have hqd := (hQb.differentiableAt (by norm_num)).hasDerivAt
    refine ⟨?_, fun j => ?_⟩
    · have h := ((avgCLM.hasFDerivAt.comp_hasDerivAt b hfd).congr_of_eventuallyEq
        (hb.mono fun _ h' => h'.1.symm)).unique (hasDerivAt_const b 0)
      exact h
    · have hl := ((coordCLM j).hasFDerivAt.comp_hasDerivAt b hfd).neg
      have hr := ((coordCLM j).hasFDerivAt.comp_hasDerivAt b hqd).const_mul (-μ p j)
      have hev_j : (fun s => -projCLM n (F0 (γu s, γv s)) j) =ᶠ[𝓝 b] fun s => -μ p j * Q (γu s) j :=
        hb.mono fun s hs => by
          have hj := hs.2.1 j
          change -projCLM n (F0 (γu s, γv s)) j = -μ p j * γu s j at hj
          by_cases h0 : j = 0
          · subst h0; simp only [mu_zero, neg_zero, zero_mul, Q_apply, ↓reduceIte]
            rw [show -projCLM n (F0 (γu s, γv s)) 0 = -(avg (projCLM n (F0 (γu s, γv s)))) from rfl, hs.1, neg_zero]
          · simpa only [Q_apply, h0, ↓reduceIte] using hj
      exact (hl.congr_of_eventuallyEq hev_j.symm).unique hr
  have havg_2 : avg (FuP q₀ w₂ + h₂ • Fv1P q₀) = avg r₂ := by
    have hd0 := ((avgCLM.hasFDerivAt.comp_hasDerivAt a hF_d2).congr_of_eventuallyEq
      (hev_d1.mono fun _ hb => hb.1.symm)).unique (hasDerivAt_const a 0)
    change avgCLM (FuP q₀ w₂ + h₂ • Fv1P q₀ + projCLM n (D2F0 q₀ q₁ q₁)) = 0 at hd0
    rw [map_add] at hd0
    change avg (FuP q₀ w₂ + h₂ • Fv1P q₀) + avg (projCLM n (D2F0 q₀ q₁ q₁)) = 0 at hd0
    have hr : avg r₂ = -avg (projCLM n (D2F0 q₀ q₁ q₁)) := map_neg avgCLM _
    linarith only [hd0, hr]
  have hlap_2 : lap p w₂ (-(FuP q₀ w₂ + h₂ • Fv1P q₀ - r₂)) := fun j => by
    have hcd1 : ContDiffAt ℝ 1 (deriv (fun s => Q (γu s))) a :=
      (hγQ_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    have hd2 : HasDerivAt (deriv (fun s => Q (γu s))) w₂ a := by
      change HasDerivAt _ (iteratedDeriv 2 (fun s => Q (γu s)) a) a
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
      exact (hcd1.differentiableAt (by norm_num)).hasDerivAt
    have hl := ((coordCLM j).hasFDerivAt.comp_hasDerivAt a hF_d2).neg
    have hr := ((coordCLM j).hasFDerivAt.comp_hasDerivAt a hd2).const_mul (-μ p j)
    have heq := (hl.congr_of_eventuallyEq (hev_d1.mono fun _ hb => (hb.2 j).symm)).unique hr
    change -(FuP q₀ w₂ + h₂ • Fv1P q₀ + projCLM n (D2F0 q₀ q₁ q₁)) j = -μ p j * w₂ j at heq
    rwa [show FuP q₀ w₂ + h₂ • Fv1P q₀ - r₂ = FuP q₀ w₂ + h₂ • Fv1P q₀ + projCLM n (D2F0 q₀ q₁ q₁) by
      dsimp only [r₂]; abel]
  -- Uniform bounds via `hgt_solve_rep`:
  have hFu_q := hFuP_bd q₀ hq_rq
  have hFv_q := hFv1P_bd q₀ hq_rq
  obtain ⟨_, _, hw1_bd, hh1_bd⟩ := hgt_solve_rep hL havg_w1 hFu_q hFv_q havg_1 hlap_1
  have hr1_bd : ‖r₁‖ ≤ μ p 1 / 16 := by
    dsimp only [r₁]; rw [norm_neg]
    exact ((FuP q₀).le_opNorm _).trans (by rw [FoldExit.Spectral.norm_flat, abs_one, mul_one]; exact hFu_q)
  have hw1_B : ‖w₁‖ ≤ B_w1 := hw1_bd.trans (by dsimp only [B_w1]; gcongr)
  have hh1_B : |h₁| ≤ B_h1 := hh1_bd.trans (by dsimp only [B_h1]; gcongr)
  have hq1_B : ‖q₁‖ ≤ B_q1 := by
    dsimp only [q₁, B_q1]; rw [Prod.norm_def]
    refine max_le ?_ (by rw [FoldExit.Spectral.norm_flat]; exact hh1_B.trans (le_max_right _ _))
    exact ((norm_add_le _ _).trans (by rw [FoldExit.Spectral.norm_flat, abs_one]; linarith only [hw1_B])).trans
      (le_max_left _ _)
  obtain ⟨_, _, hw2_bd, hh2_bd⟩ := hgt_solve_rep hL havg_w2 hFu_q hFv_q havg_2 hlap_2
  have hr2_bd : ‖r₂‖ ≤ B_r2 := by
    dsimp only [r₂, B_r2]; rw [norm_neg]
    calc ‖projCLM n (D2F0 q₀ q₁ q₁)‖
        ≤ ‖D2F0 q₀ q₁ q₁‖ := ((projCLM n).le_opNorm _).trans
          (by have := mul_le_mul_of_nonneg_right (norm_projCLM_le'' n) (norm_nonneg (D2F0 q₀ q₁ q₁)); linarith)
      _ ≤ ‖D2F0 q₀ q₁‖ * ‖q₁‖ := (D2F0 q₀ q₁).le_opNorm q₁
      _ ≤ (‖D2F0 q₀‖ * ‖q₁‖) * ‖q₁‖ := mul_le_mul_of_nonneg_right ((D2F0 q₀).le_opNorm q₁) (norm_nonneg q₁)
      _ ≤ (M₂ * B_q1) * B_q1 := mul_le_mul (mul_le_mul (hD2_bd q₀ (hball hq_rq).2.2.2.2) hq1_B (norm_nonneg _) hM₂.le) hq1_B (norm_nonneg _) (by positivity)
      _ = M₂ * B_q1 ^ 2 := by ring
  have hw2_B : ‖w₂‖ ≤ B_w2 := hw2_bd.trans (by dsimp only [B_w2]; gcongr)
  have hh2_B : |h₂| ≤ B_h2 := hh2_bd.trans (by dsimp only [B_h2]; gcongr)
  exact ⟨havg_w1, havg_w2, havg_1, hlap_1, havg_2, hlap_2, hw1_B, hh1_B, hq1_B, hw2_B, hh2_B⟩

private lemma hgt_step_z {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {r_q r_D2 M₁ r_h2 : ℝ} (hM₁ : 0 < M₁)
    (hball : ∀ ⦃y : X × X⦄, dist y (0, 0) < r_q →
      ‖(fderiv ℝ (fun q : X × X => F p 0 0 q.1 q.2) y).comp (ContinuousLinearMap.inl ℝ X X)‖ ≤ μ p 1 / 16 ∧
      ‖fderiv ℝ (fun q : X × X => F p 0 0 q.1 q.2) y (0, flat 1) - flat (-1)‖ ≤ 1 / 4 ∧
      ‖fderiv ℝ (fun q : X × X => F p 0 0 q.1 q.2) y‖ ≤ M₁ ∧
      DifferentiableAt ℝ (fderiv ℝ (fun q : X × X => F p 0 0 q.1 q.2)) y ∧
      y ∈ Metric.ball ((0 : X), (0 : X)) r_D2)
    (hmem : ∀ (a : ℝ) (z : X), |a| < r_h2 → proj n z = z → avg z = 0 → ‖z‖ < r_h2 →
      let g := buildChart fc n; let v := flat (g.hgt a z) + z; let u := g.U a v;
      |a| < fc.A_c ∧ ‖z‖ < fc.Z_c ∧ inside n g v ∧
      ‖u‖ < r_q ∧ ‖v‖ < r_q ∧ dist (u, v) (0, 0) < r_q ∧
      |a| < fc.fb.gp.A_g ∧ ‖v‖ < fc.fb.gp.V_g)
    (hFuP_bd : ∀ q : X × X, dist q (0, 0) < r_q →
      ‖(projCLM n).comp ((fderiv ℝ (fun q : X × X => F p 0 0 q.1 q.2) q).comp (ContinuousLinearMap.inl ℝ X X))‖ ≤ μ p 1 / 16)
    (hFv1P_bd : ∀ q : X × X, dist q (0, 0) < r_q →
      ‖projCLM n (fderiv ℝ (fun q : X × X => F p 0 0 q.1 q.2) q (0, flat 1)) - flat (-1)‖ ≤ 1 / 4)
    {a₂ : ℝ} {z₁ z₂ : X} (ha₂ : |a₂| < r_h2)
    (hzp₁ : proj n z₁ = z₁) (hz0₁ : avg z₁ = 0) (hz₁ : ‖z₁‖ < r_h2)
    (hzp₂ : proj n z₂ = z₂) (hz0₂ : avg z₂ = 0) (hz₂ : ‖z₂‖ < r_h2) :
    let g := buildChart fc n
    let γ : ℝ → X → X × X := fun a z => (g.U a (flat (g.hgt a z) + z), flat (g.hgt a z) + z)
    let B_wz := 2 * (μ p 1)⁻¹ * ((1 + 1 / 3 : ℝ) * M₁)
    let B_hz := (4 / 3 : ℝ) * (M₁ + (μ p 1 / 16) * B_wz)
    ‖γ a₂ z₁ - γ a₂ z₂‖ ≤ max B_wz (B_hz + 1) * ‖z₁ - z₂‖ := by
  let hL := fc.fb.hL; let gp := fc.fb.gp; let g := buildChart fc n
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  let F0 : X × X → X := fun q => F p 0 0 q.1 q.2
  let DF0 := fun q => fderiv ℝ F0 q
  let FuP := fun q => (projCLM n).comp ((DF0 q).comp (ContinuousLinearMap.inl ℝ X X))
  let Fv1P := fun q => projCLM n (DF0 q (0, flat 1))
  let γ : ℝ → X → X × X := fun a z => (g.U a (flat (g.hgt a z) + z), flat (g.hgt a z) + z)
  let B_wz := 2 * (μ p 1)⁻¹ * ((1 + 1 / 3 : ℝ) * M₁)
  let B_hz := (4 / 3 : ℝ) * (M₁ + (μ p 1 / 16) * B_wz)
  dsimp only
  let dz := z₂ - z₁
  let zt : ℝ → X := fun t => z₁ + t • dz
  let ht : ℝ → ℝ := fun t => g.hgt a₂ (zt t)
  let vt : ℝ → X := fun t => flat (ht t) + zt t
  let ut : ℝ → X := fun t => g.U a₂ (vt t)
  have hz_mem : ∀ t ∈ Icc (0 : ℝ) 1, proj n (zt t) = zt t ∧ avg (zt t) = 0 ∧ ‖zt t‖ < r_h2 := fun t ht' => by
    refine ⟨by dsimp only [zt, dz]; rw [← projCLM_eq_proj, map_add, map_smul, map_sub,
        projCLM_eq_proj, projCLM_eq_proj, hzp₁, hzp₂],
      by simp only [zt, dz, avg, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub,
            Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
         rw [show z₁ 0 = 0 from hz0₁, show z₂ 0 = 0 from hz0₂]; ring,
      by have hrew : zt t = (1 - t) • z₁ + t • z₂ := by dsimp only [zt, dz]; module
         rw [hrew]; refine (norm_add_le _ _).trans_lt ?_
         simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht'.2), abs_of_nonneg ht'.1]
         by_cases htz : t = 0
         · rw [htz]; linarith only [hz₁]
         · have htp : 0 < t := lt_of_le_of_ne ht'.1 (Ne.symm htz)
           nlinarith only [sub_nonneg.mpr ht'.2, htp, hz₁, hz₂]⟩
  have h1 := norm_sub_le_of_left_deriv (f := fun t => (ut t, vt t))
    (f' := fun t => (deriv ut t, flat (deriv ht t) + dz))
    (a := 0) (b := 1) (M := max B_wz (B_hz + 1) * ‖dz‖) zero_le_one (by positivity)
    (fun t htm => by
      obtain ⟨hzp, hz0, hzn⟩ := hz_mem t htm
      obtain ⟨ha_A, hz_Z, _, _, _, _, _, hv_gp⟩ := hmem a₂ (zt t) ha₂ hzp hz0 hzn
      have hzt_c : ContinuousAt zt t := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hh_c := ContinuousAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun s : ℝ => (a₂, zt s))
        (chart_hgt_contDiffAt fc n (by linarith only [ha_A, fc.hA_eq, fc.fb.hA₀_pos]) hz_Z).continuousAt
        (continuousAt_const.prodMk hzt_c)
      have hv_c := (Geometry.flatCLM.continuous.continuousAt.comp hh_c).add hzt_c
      have hu_c := ContinuousAt.comp (g := fun q : ℝ × X => g.U q.1 q.2) (f := fun s : ℝ => (a₂, vt s))
        (contDiffAt_graphU_five hL gp n a₂ (lt_of_lt_of_le hv_gp gp.hV_le_R)).continuousAt
        (continuousAt_const.prodMk hv_c)
      exact (hu_c.prodMk hv_c).continuousWithinAt)
    (fun t htm => by
      obtain ⟨hzp, hz0, hzn⟩ := hz_mem t ⟨htm.1.le, htm.2⟩
      obtain ⟨ha_A, hz_Z, _, _, _, _, _, hv_gp⟩ := hmem a₂ (zt t) ha₂ hzp hz0 hzn
      have hzt_d : HasDerivAt zt dz t :=
        (((hasDerivAt_id t).smul_const dz).const_add z₁).congr_deriv (one_smul _ _)
      have hh_cd := ContDiffAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun s : ℝ => (a₂, zt s)) t
        (chart_hgt_contDiffAt fc n (by linarith only [ha_A, fc.hA_eq, fc.fb.hA₀_pos]) hz_Z)
        (contDiffAt_const.prodMk (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)))
      have hh_d := (hh_cd.differentiableAt (by norm_num)).hasDerivAt
      have hv_d : HasDerivAt vt (flat (deriv ht t) + dz) t :=
        (Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt t hh_d).add hzt_d
      have hu_cd := ContDiffAt.comp (g := fun q : ℝ × X => g.U q.1 q.2) (f := fun s : ℝ => (a₂, vt s)) t
        (contDiffAt_graphU_five hL gp n a₂ (lt_of_lt_of_le hv_gp gp.hV_le_R))
        (contDiffAt_const.prodMk ((Geometry.flatCLM.contDiff.contDiffAt.comp t hh_cd).add
          (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))))
      exact ((hu_cd.differentiableAt (by norm_num)).hasDerivAt.prodMk hv_d).hasDerivWithinAt)
    (fun t htm => by
      obtain ⟨hzp, hz0, hzn⟩ := hz_mem t ⟨htm.1.le, htm.2⟩
      obtain ⟨ha_A, hz_Z, _, _, _, hq_rq, ha_gp, hv_gp⟩ := hmem a₂ (zt t) ha₂ hzp hz0 hzn
      have hch := chartOK_buildChart fc n (B := ⟨0, 0, 0, 0⟩) (by simpa using fc.hA_pos) fc.hV_pos
      have hzt_d : HasDerivAt zt dz t :=
        (((hasDerivAt_id t).smul_const dz).const_add z₁).congr_deriv (one_smul _ _)
      have hh_cd := ContDiffAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun s : ℝ => (a₂, zt s)) t
        (chart_hgt_contDiffAt fc n (by linarith only [ha_A, fc.hA_eq, fc.fb.hA₀_pos]) hz_Z)
        (contDiffAt_const.prodMk (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)))
      have hv_d : HasDerivAt vt (flat (deriv ht t) + dz) t :=
        (Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt t (hh_cd.differentiableAt (by norm_num)).hasDerivAt).add hzt_d
      have hu_cd := ContDiffAt.comp (g := fun q : ℝ × X => g.U q.1 q.2) (f := fun s : ℝ => (a₂, vt s)) t
        (contDiffAt_graphU_five hL gp n a₂ (lt_of_lt_of_le hv_gp gp.hV_le_R))
        (contDiffAt_const.prodMk ((Geometry.flatCLM.contDiff.contDiffAt.comp t hh_cd).add
          (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))))
      have hu_d : HasDerivAt ut (deriv ut t) t := (hu_cd.differentiableAt (by norm_num)).hasDerivAt
      have hev_t : ∀ᶠ s in 𝓝 t,
          avg (projCLM n (F0 (ut s, vt s))) = 0 ∧
          lap p (ut s) (-projCLM n (F0 (ut s, vt s))) ∧ avg (ut s) = a₂ := by
        filter_upwards [hv_d.continuousAt.eventually (continuous_norm.continuousAt.eventually (gt_mem_nhds hv_gp)),
          hzt_d.continuousAt.eventually (continuous_norm.continuousAt.eventually (gt_mem_nhds hz_Z))] with s hsv hsz
        have hmc_s := hch.2.2.2.2.2.1 (zt s)
          (by dsimp only [zt, dz]; rw [← projCLM_eq_proj, map_add, map_smul, map_sub,
                projCLM_eq_proj, projCLM_eq_proj, hzp₁, hzp₂])
          (by simp only [zt, dz, avg, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub,
                Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
              rw [show z₁ 0 = 0 from hz0₁, show z₂ 0 = 0 from hz0₂]; ring) hsz
        have hinv := invariantAt_of_fluct_eq hL gp n g rfl ha_gp hsv
        have hsp0 : speed p n g a₂ (vt s) = 0 := (hmc_s.2.2.2 a₂ ha_A).2.1
        have heqF : projCLM n (F0 (ut s, vt s)) = F p n 0 (ut s) (vt s) := proj_F_zero_eq' p n 0 _ _
        refine ⟨heqF ▸ hsp0, fun j => ?_, hinv.1⟩
        have hlj := hinv.2.2.2.2.2 j
        rw [show avg (F p n 0 (ut s) (vt s)) = 0 from hsp0, zero_smul, zero_sub] at hlj
        rwa [heqF]
      have havg_wt : avg (deriv ut t) = 0 := by
        have h := ((avgCLM.hasFDerivAt.comp_hasDerivAt t hu_d).congr_of_eventuallyEq
          (hev_t.mono fun _ hb => hb.2.2.symm)).unique (hasDerivAt_const t a₂)
        exact h
      have hF0_qt : ContDiffAt ℝ 2 F0 (ut t, vt t) :=
        (ContDiffAt.comp (g := fun y : ℝ × X × X => F p 0 y.1 y.2.1 y.2.2)
          (f := fun q : X × X => ((0 : ℝ), q.1, q.2)) (ut t, vt t)
          (contDiffAt_F hL 0 (safe_graphU hL gp n ha_gp hv_gp))
          ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)).of_le (by norm_num)
      let r_t := -projCLM n (DF0 (ut t, vt t) (0, dz))
      have hF_dt : HasDerivAt (fun s => projCLM n (F0 (ut s, vt s)))
          (FuP (ut t, vt t) (deriv ut t) + deriv ht t • Fv1P (ut t, vt t) - r_t) t := by
        have h1 := ((projCLM n).hasFDerivAt.comp (ut t, vt t)
          (hF0_qt.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t (hu_d.prodMk hv_d)
        refine h1.congr_deriv ?_
        have hsp : (deriv ut t, flat (deriv ht t) + dz) =
            (deriv ut t, (0 : X)) + deriv ht t • ((0 : X), flat 1) + ((0 : X), dz) := by
          ext j
          · simp
          · simp only [Prod.snd_add, Prod.smul_snd, lp.coeFn_add, lp.coeFn_smul,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, flat_apply, lp.coeFn_zero, Pi.zero_apply]
            by_cases hj : j = 0 <;> simp [hj]
        rw [ContinuousLinearMap.comp_apply, hsp]
        change projCLM n (DF0 (ut t, vt t) ((deriv ut t, 0) + deriv ht t • (0, flat 1) + (0, dz))) = _
        rw [map_add (DF0 _), map_add (DF0 _), map_smul (DF0 _),
          map_add (projCLM n), map_add (projCLM n), map_smul (projCLM n)]
        change FuP (ut t, vt t) (deriv ut t) + deriv ht t • Fv1P (ut t, vt t) + projCLM n (DF0 (ut t, vt t) (0, dz)) = _
        dsimp only [r_t]; abel
      have havg_rt : avg (FuP (ut t, vt t) (deriv ut t) + deriv ht t • Fv1P (ut t, vt t)) = avg r_t := by
        have hd0 := ((avgCLM.hasFDerivAt.comp_hasDerivAt t hF_dt).congr_of_eventuallyEq
          (hev_t.mono fun _ hb => hb.1.symm)).unique (hasDerivAt_const t 0)
        change avgCLM (_ - r_t) = 0 at hd0; rw [map_sub] at hd0; exact sub_eq_zero.mp hd0
      have hlap_rt : lap p (deriv ut t) (-(FuP (ut t, vt t) (deriv ut t) + deriv ht t • Fv1P (ut t, vt t) - r_t)) :=
        fun j => by
          have hl := ((coordCLM j).hasFDerivAt.comp_hasDerivAt t hF_dt).neg
          have hr := ((coordCLM j).hasFDerivAt.comp_hasDerivAt t hu_d).const_mul (-μ p j)
          exact (hl.congr_of_eventuallyEq (hev_t.mono fun _ hb => (hb.2.1 j).symm)).unique hr
      obtain ⟨_, _, hwt_bd, hht_bd⟩ := hgt_solve_rep hL havg_wt
        (hFuP_bd _ hq_rq) (hFv1P_bd _ hq_rq) havg_rt hlap_rt
      have hrt_bd : ‖r_t‖ ≤ M₁ * ‖dz‖ := by
        dsimp only [r_t]; rw [norm_neg]
        calc ‖projCLM n (DF0 (ut t, vt t) (0, dz))‖
            ≤ ‖DF0 (ut t, vt t) (0, dz)‖ := ((projCLM n).le_opNorm _).trans
              (by have := mul_le_mul_of_nonneg_right (norm_projCLM_le'' n) (norm_nonneg (DF0 (ut t, vt t) (0, dz))); linarith)
          _ ≤ ‖DF0 (ut t, vt t)‖ * ‖((0 : X), dz)‖ := (DF0 _).le_opNorm _
          _ ≤ M₁ * ‖dz‖ := mul_le_mul (hball hq_rq).2.2.1 (by simp [Prod.norm_def]) (norm_nonneg _) hM₁.le
      have hw_le : ‖deriv ut t‖ ≤ B_wz * ‖dz‖ :=
        hwt_bd.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrt_bd (by norm_num)) (by positivity)).trans_eq
          (by dsimp only [B_wz]; ring))
      have hh_le : |deriv ht t| ≤ B_hz * ‖dz‖ :=
        hht_bd.trans ((mul_le_mul_of_nonneg_left (add_le_add hrt_bd (mul_le_mul_of_nonneg_left hw_le (by positivity)))
          (by norm_num)).trans_eq (by dsimp only [B_hz]; ring))
      rw [Prod.norm_def]; refine max_le (hw_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) ?_
      have hv_le : ‖flat (deriv ht t) + dz‖ ≤ (B_hz + 1) * ‖dz‖ := by
        have h1 := norm_add_le (flat (deriv ht t)) dz
        rw [FoldExit.Spectral.norm_flat] at h1
        linarith only [h1, hh_le]
      exact hv_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have h0 : (ut 0, vt 0) = γ a₂ z₁ := by simp [ut, vt, ht, zt, γ]
  have h1' : (ut 1, vt 1) = γ a₂ z₂ := by simp [ut, vt, ht, zt, dz, γ]
  rw [h0, h1', sub_zero, mul_one, norm_sub_rev] at h1
  rwa [show ‖dz‖ = ‖z₁ - z₂‖ by dsimp only [dz]; exact norm_sub_rev _ _] at h1

private lemma exists_F0_ball {p : Model} (ip : IncomingParams p) (ha : admissible p) :
    let F0 : X × X → X := fun q => F p 0 0 q.1 q.2
    let DF0 := fun q => fderiv ℝ F0 q
    let D2F0 := fun q => fderiv ℝ DF0 q
    ∃ r_q > (0 : ℝ), ∃ r_D2 > (0 : ℝ), ∃ M₁ > (0 : ℝ), ∃ M₂ > (0 : ℝ), ∃ M₃ > (0 : ℝ),
      (∀ x ∈ Metric.ball ((0 : X), (0 : X)) r_D2, ‖D2F0 x‖ ≤ M₂) ∧
      (∀ x ∈ Metric.ball ((0 : X), (0 : X)) r_D2, ∀ y ∈ Metric.ball ((0 : X), (0 : X)) r_D2,
        ‖D2F0 x - D2F0 y‖ ≤ M₃ * ‖x - y‖) ∧
      (∀ ⦃y : X × X⦄, dist y (0, 0) < r_q →
        ‖(DF0 y).comp (ContinuousLinearMap.inl ℝ X X)‖ ≤ μ p 1 / 16 ∧
        ‖DF0 y (0, flat 1) - flat (-1)‖ ≤ 1 / 4 ∧
        ‖DF0 y‖ ≤ M₁ ∧
        DifferentiableAt ℝ DF0 y ∧
        y ∈ Metric.ball ((0 : X), (0 : X)) r_D2) := by
  have hL : 0 < p.L := ha.1
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  dsimp only
  have h0e : (0 : ℝ) ∈ Icc 0 ip.e_safe := ⟨le_rfl, ip.he_safe_pos.le⟩
  have h0n : ‖(0 : X)‖ < ip.R_inc := by simpa using ip.hR_inc_pos
  have hs0 : safe p 0 0 0 := ip.hsafe_ball 0 h0e 0 0 h0n h0n
  let F0 : X × X → X := fun q => F p 0 0 q.1 q.2
  have hF0_cd : ContDiffAt ℝ ∞ F0 (0, 0) :=
    ContDiffAt.comp (g := fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2)
      (f := fun q : X × X => ((0 : ℝ), q.1, q.2)) (0, 0)
      (contDiffAt_F hL 0 hs0) (contDiffAt_const.prodMk contDiffAt_id)
  let DF0 : X × X → (X × X) →L[ℝ] X := fun q => fderiv ℝ F0 q
  let D2F0 : X × X → (X × X) →L[ℝ] (X × X) →L[ℝ] X := fun q => fderiv ℝ DF0 q
  have hDF0_cd : ContDiffAt ℝ 3 DF0 (0, 0) := hF0_cd.fderiv_right (by simp : (3 : WithTop ℕ∞) + 1 ≤ ∞)
  have hD2F0_cd : ContDiffAt ℝ 2 D2F0 (0, 0) := hDF0_cd.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hDu0 : (DF0 (0, 0)).comp (ContinuousLinearMap.inl ℝ X X) = 0 := by
    have hd := (hF0_cd.differentiableAt (by simp)).hasFDerivAt
    have hinl : HasFDerivAt (fun u' : X => (u', (0 : X))) (ContinuousLinearMap.inl ℝ X X) 0 :=
      (hasFDerivAt_id 0).prodMk (hasFDerivAt_const 0 0)
    have hc := hd.comp (g := F0) (f := fun u' : X => (u', (0 : X))) 0 hinl
    have hce : (F0 ∘ fun u' : X => (u', (0 : X))) = fun u' => F p 0 0 u' 0 := rfl
    rw [hce] at hc; rw [← hc.fderiv]
    ext y j; rw [fderiv_F_u hL 0 hs0]; simp only [proj_zero, zero_apply, lp.coeFn_zero]
    have hd1 : fderiv ℝ p.f (0, 0, 0) (1, 0, 0) = 0 := by
      have ⟨_, _, C, _, hev⟩ := ha
      have hbd : ∀ᶠ t : ℝ in 𝓝 0, |p.H (t, 0, 0)| ≤ C * |t| ^ 3 :=
        ((continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)).eventually hev).mono
          fun t ht => by simpa using ht.2 le_rfl
      have hH0 : p.H (0, 0, 0) = 0 := by simpa [abs_nonpos_iff] using hbd.self_of_nhds
      have hHd : HasDerivAt (fun t : ℝ => p.H (t, 0, 0)) 0 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have ht0 : Tendsto (fun t : ℝ => C * |t| ^ 2) (𝓝[≠] 0) (𝓝 0) := by
          have hc : ContinuousAt (fun t : ℝ => C * |t| ^ 2) 0 :=
            continuousAt_const.mul (continuous_abs.continuousAt.pow 2)
          have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
          rwa [abs_zero, zero_pow (by norm_num), mul_zero] at h
        refine squeeze_zero_norm' ?_ ht0
        filter_upwards [nhdsWithin_le_nhds hbd, self_mem_nhdsWithin] with t ht (hne : t ≠ 0)
        rw [Real.norm_eq_abs, zero_add, hH0, sub_zero, smul_eq_mul, abs_mul, abs_inv]
        calc |t|⁻¹ * |p.H (t, 0, 0)| ≤ |t|⁻¹ * (C * |t| ^ 3) := mul_le_mul_of_nonneg_left ht (by positivity)
          _ = C * |t| ^ 2 := by have := abs_ne_zero.mpr hne; field_simp [this]
      have hfd := ((contDiffAt_f_reaction hev.self_of_nhds.1.1).differentiableAt (by simp)).hasFDerivAt
      have hp1 : HasDerivAt (fun t : ℝ => (t, (0 : ℝ), (0 : ℝ))) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) 0 :=
        (hasDerivAt_id 0).prodMk ((hasDerivAt_const 0 0).prodMk (hasDerivAt_const 0 0))
      exact (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℝ), (0 : ℝ))) 0 hfd hp1).unique
        (((by simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).sub_const (0 : ℝ) :
          HasDerivAt (fun t : ℝ => t ^ 2 - (0 : ℝ)) 0 0).fun_add hHd).congr_deriv (by ring))
    have hfn : (fun x => fderiv ℝ p.f (value p 0 x, value p 0 x, 0) (1, 0, 0) * value p y x) = fun _ => 0 :=
      funext fun x => by simp [value_zero, hd1]
    change (bundle (analysis p fun x => fderiv ℝ p.f (value p 0 x, value p 0 x, 0) (1, 0, 0) * value p y x)) j = 0
    rw [hfn, show analysis p (fun _ => (0 : ℝ)) = fun _ => 0 from funext fun _ => by simp [analysis]]
    have hmem0 : Memℓp (fun _ : ℕ => (0 : ℝ)) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]; simp
    rw [bundle_apply_of_mem hmem0 j]
  have hDv0 : DF0 (0, 0) (0, flat 1) = flat (-1) := by
    have hd := (hF0_cd.differentiableAt (by simp)).hasFDerivAt
    have hinr : HasFDerivAt (fun v' : X => ((0 : X), v')) (ContinuousLinearMap.inr ℝ X X) 0 :=
      (hasFDerivAt_const 0 0).prodMk (hasFDerivAt_id 0)
    have hc := hd.comp (g := F0) (f := fun v' : X => ((0 : X), v')) 0 hinr
    have hce : (F0 ∘ fun v' : X => ((0 : X), v')) = fun v' => F p 0 0 0 v' := rfl
    rw [hce] at hc
    have h1 := (congrArg (fun T : X →L[ℝ] X => T (flat 1)) hc.fderiv).symm
    change DF0 (0, 0) (0, flat 1) = fderiv ℝ (fun v' => F p 0 0 0 v') 0 (flat 1) at h1
    rw [h1, fderiv_F_v_eq_mulX hL 0 hs0, proj_zero]
    have hb : bundle (pointwise p (fun z => fderiv ℝ p.f z (0, 1, 0)) 0 0 0) = flat (-1) := by
      have hfn : pointwise p (fun z => fderiv ℝ p.f z (0, 1, 0)) 0 0 0 =
          fun j => if j = 0 then (-1 : ℝ) else 0 := funext fun j => by
        dsimp only [pointwise, analysis]
        simp_rw [value_zero, d2_f_zero_eq_neg_one ha]
        by_cases hj : j = 0
        · subst hj; simp [mode, q_zero]; field_simp [hL.ne']
        · simp only [hj, ↓reduceIte, mode]
          have ho := integral_mode_mul_mode hL 0 j
          rw [ite_eq_right (Ne.symm hj)] at ho
          have hm0 : ∀ x, mode p 0 x = 1 := fun _ => by simp [mode]
          simp_rw [hm0, one_mul] at ho
          rw [show (∫ x in -(p.L / 2)..(p.L / 2), (-1 : ℝ) * (Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * (x + p.L / 2) / p.L))) =
              -(∫ x in -(p.L / 2)..(p.L / 2), Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * (x + p.L / 2) / p.L)) by
            rw [← intervalIntegral.integral_neg]; congr 1; ext; ring]
          have ho' : ∫ x in -(p.L / 2)..(p.L / 2), Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * (x + p.L / 2) / p.L) = 0 := by
            have := congrArg (· * p.L) ho; simp only [zero_mul, div_mul_cancel₀ _ hL.ne'] at this
            simpa only [mode, hj, ↓reduceIte] using this
          rw [ho', neg_zero, mul_zero, zero_div]
      rw [hfn]; rfl
    rw [hb, mulX_flat p hL, neg_one_smul]; ext j; by_cases hj : j = 0 <;> simp [flat_apply, hj]
  -- Pick a uniform ball `ball (0, 0) r_q` where `DF0`, `D2F0` are bounded and `D2F0` is Lipschitz:
  let M₁ := ‖DF0 (0, 0)‖ + 1
  have hM₁ : 0 < M₁ := by positivity
  obtain ⟨r_D2, hr_D2, M₃, hM₃, M₂, hM₂, hD2_bd, hD2_lip⟩ :=
    exists_lip_bound_of_contDiffAt (hD2F0_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have hev_all : ∀ᶠ q : X × X in 𝓝 (0, 0),
      ‖(DF0 q).comp (ContinuousLinearMap.inl ℝ X X)‖ ≤ μ p 1 / 16 ∧
      ‖DF0 q (0, flat 1) - flat (-1)‖ ≤ 1 / 4 ∧
      ‖DF0 q‖ ≤ M₁ ∧
      DifferentiableAt ℝ DF0 q ∧
      q ∈ Metric.ball ((0 : X), (0 : X)) r_D2 := by
    have h1 : ∀ᶠ q in 𝓝 (0, 0), ‖(DF0 q).comp (ContinuousLinearMap.inl ℝ X X)‖ ≤ μ p 1 / 16 :=
      ((((ContinuousLinearMap.compL ℝ X (X × X) X).flip (ContinuousLinearMap.inl ℝ X X)).continuous.continuousAt.comp
        hDF0_cd.continuousAt).norm.eventually (gt_mem_nhds (by
          dsimp only [Function.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
          rw [hDu0, norm_zero]; positivity))).mono fun _ h => h.le
    have h2 : ∀ᶠ q in 𝓝 (0, 0), ‖DF0 q (0, flat 1) - flat (-1)‖ ≤ 1 / 4 :=
      (((hDF0_cd.continuousAt.clm_apply (continuousAt_const (y := ((0 : X), flat 1)))).sub
        (continuousAt_const (y := flat (-1)))).norm.eventually
        (gt_mem_nhds (by dsimp only [Pi.sub_apply]; rw [hDv0, sub_self, norm_zero]; norm_num))).mono fun _ h => h.le
    have h0 : ∀ᶠ q in 𝓝 (0, 0), ‖DF0 q‖ ≤ M₁ :=
      (hDF0_cd.continuousAt.norm.eventually (gt_mem_nhds (by dsimp only [M₁]; linarith))).mono fun _ h => h.le
    have h3 : ∀ᶠ q in 𝓝 (0, 0), DifferentiableAt ℝ DF0 q :=
      (hDF0_cd.eventually (by norm_num : (3 : WithTop ℕ∞) ≠ ∞)).mono fun _ h => h.differentiableAt (by norm_num)
    exact h1.and (h2.and (h0.and (h3.and (Metric.ball_mem_nhds (0, 0) hr_D2))))
  obtain ⟨r_q, hr_q, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
  exact ⟨r_q, hr_q, r_D2, hr_D2, M₁, hM₁, M₂, hM₂, M₃, hM₃, hD2_bd, hD2_lip, hball⟩

/-- Rank-uniform Lipschitz bound on `iteratedDeriv 2 (fun b => (buildChart ip.rp.fc n).hgt b z) a`
near `(0, 0)`. -/
theorem exists_hgt_d2_lip {p : Model} (ip : IncomingParams p) (ha : admissible p) :
    ∃ r_h2 > (0 : ℝ), r_h2 ≤ min ip.rp.fc.A_c ip.rp.fc.Z_c ∧ ∃ L_h2 > (0 : ℝ),
      ∀ (n : ℕ) {a₁ a₂ : ℝ} {z₁ z₂ : X},
        let g := buildChart ip.rp.fc n
        |a₁| < r_h2 → |a₂| < r_h2 →
        proj n z₁ = z₁ → avg z₁ = 0 → ‖z₁‖ < r_h2 →
        proj n z₂ = z₂ → avg z₂ = 0 → ‖z₂‖ < r_h2 →
        |iteratedDeriv 2 (fun b => g.hgt b z₁) a₁ -
          iteratedDeriv 2 (fun b => g.hgt b z₂) a₂| ≤
          L_h2 * (|a₁ - a₂| + ‖z₁ - z₂‖) := by
  have hL : 0 < p.L := ha.1
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  let fc := ip.rp.fc; let gp := fc.fb.gp
  let F0 : X × X → X := fun q => F p 0 0 q.1 q.2
  let DF0 : X × X → (X × X) →L[ℝ] X := fun q => fderiv ℝ F0 q
  let D2F0 : X × X → (X × X) →L[ℝ] (X × X) →L[ℝ] X := fun q => fderiv ℝ DF0 q
  obtain ⟨r_q, hr_q, r_D2, hr_D2, M₁, hM₁, M₂, hM₂, M₃, hM₃, hD2_bd, hD2_lip, hball⟩ := exists_F0_ball ip ha
  let C_f := (8 / 3 : ℝ) * fc.fb.C_a0 * (2 * fc.fb.C_z + 1)
  have hC_f : 0 < C_f := by have := fc.fb.hC_a0_pos; have := fc.fb.hC_z_pos; positivity
  let K_h := 2 * fc.fb.C_z + (11 / 4 : ℝ) * (1 + C_f) ^ 2
  have hK_h : 0 < K_h := by have := fc.fb.hC_z_pos; positivity
  let r_h2 := min (min fc.A_c fc.Z_c)
    (min (min 1 fc.fb.V₀) (min (r_q / (K_h + 2)) (r_q / (2 + gp.C_v))))
  have hr_h2 : 0 < r_h2 := by
    have := fc.hA_pos; have := fc.hZ_pos; have := fc.fb.hV₀_pos; have := gp.hC_v_pos; positivity
  -- Uniform bounds for `q' = (flat 1 + w₁, flat h₁)`, `q_z' = (w_z, flat h_z + dz)`, and `q'' = (w₂, flat h₂)`:
  let B_w1 := 2 * (μ p 1)⁻¹ * ((1 + 1 / 3 : ℝ) * (μ p 1 / 16))
  let B_h1 := (4 / 3 : ℝ) * (μ p 1 / 16 + (μ p 1 / 16) * B_w1)
  let B_q1 := max (1 + B_w1) B_h1
  let B_wz := 2 * (μ p 1)⁻¹ * ((1 + 1 / 3 : ℝ) * M₁)
  let B_hz := (4 / 3 : ℝ) * (M₁ + (μ p 1 / 16) * B_wz)
  let L_γ := max (max (1 + B_w1) B_h1) (max B_wz (B_hz + 1))
  let B_r2 := M₂ * B_q1 ^ 2
  let B_w2 := 2 * (μ p 1)⁻¹ * ((1 + 1 / 3 : ℝ) * B_r2)
  let B_h2 := (4 / 3 : ℝ) * (B_r2 + (μ p 1 / 16) * B_w2)
  let L_DF := M₂ * L_γ
  let L_D2 := M₃ * L_γ
  let K_w := 2 * (μ p 1)⁻¹
  let L_w1 := (4 / 3 : ℝ) * K_w * (L_DF * B_w1 + B_h1 * L_DF + L_DF)
  let L_h1 := (4 / 3 : ℝ) * (L_DF + (μ p 1 / 16) * L_w1 + L_DF * B_w1 + B_h1 * L_DF)
  let L_q1 := max L_w1 L_h1
  let L_r2 := L_D2 * B_q1 ^ 2 + 2 * M₂ * B_q1 * L_q1
  let L_w2 := (4 / 3 : ℝ) * K_w * (L_DF * B_w2 + B_h2 * L_DF + L_r2)
  let L_h2 := (4 / 3 : ℝ) * (L_r2 + (μ p 1 / 16) * L_w2 + L_DF * B_w2 + B_h2 * L_DF)
  refine ⟨r_h2, hr_h2, min_le_left _ _, L_h2, by positivity, ?_⟩
  intro n a₁ a₂ z₁ z₂ g ha₁ ha₂ hzp₁ hz0₁ hz₁ hzp₂ hz0₂ hz₂
  -- Helper 1: ball membership along `γ(a, z) = (g.U a (flat (g.hgt a z) + z), flat (g.hgt a z) + z)`
  have hmem : ∀ (a : ℝ) (z : X), |a| < r_h2 → proj n z = z → avg z = 0 → ‖z‖ < r_h2 →
      let v := flat (g.hgt a z) + z
      let u := g.U a v
      |a| < fc.A_c ∧ ‖z‖ < fc.Z_c ∧ inside n g v ∧
      ‖u‖ < r_q ∧ ‖v‖ < r_q ∧ dist (u, v) (0, 0) < r_q ∧
      |a| < gp.A_g ∧ ‖v‖ < gp.V_g := by
    intro a z ha hzp hz0 hz v u
    have ha_A : |a| < fc.A_c := lt_of_lt_of_le ha ((min_le_left _ _).trans (min_le_left _ _))
    have hz_Z : ‖z‖ < fc.Z_c := lt_of_lt_of_le hz ((min_le_left _ _).trans (min_le_right _ _))
    have hr1 : r_h2 ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hr_v : r_h2 ≤ r_q / (K_h + 2) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr_u : r_h2 ≤ r_q / (2 + gp.C_v) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hch := chartOK_buildChart fc n (B := ⟨0, 0, 0, 0⟩) (by simpa using fc.hA_pos) fc.hV_pos
    have hmc := hch.2.2.2.2.2.1 z hzp hz0 hz_Z
    have hsp := hmc.2.2.2 a ha_A
    have hmin_le : |g.hgt (g.fold z) z| ≤ 2 * fc.fb.C_z * ‖z‖ := by
      have hm := hgt_min_lipschitz fc n hz_Z (by rw [norm_zero]; exact fc.hZ_pos)
      rwa [hch.2.2.2.1, hch.2.2.2.2.1, sub_zero, sub_zero] at hm
    have hfold_le : |g.fold z| ≤ C_f * ‖z‖ := chart_fold_norm_le fc n hz_Z
    have hquad := (chart_hgt_quad fc n ha_A.le hz_Z).2
    have hdiff_le : |a - g.fold z| ≤ (1 + C_f) * r_h2 := by
      have := abs_sub a (g.fold z)
      nlinarith only [this, ha.le, hfold_le, hz.le, hC_f]
    have hh_le : |g.hgt a z| ≤ K_h * r_h2 := by
      have h0 : 0 ≤ g.hgt a z - g.hgt (g.fold z) z :=
        le_trans (by positivity) (chart_hgt_quad fc n ha_A.le hz_Z).1
      have hsq : (a - g.fold z) ^ 2 ≤ ((1 + C_f) * r_h2) ^ 2 := by
        rw [← sq_abs (a - g.fold z)]; exact sq_le_sq' (by linarith [abs_nonneg (a - g.fold z)]) hdiff_le
      have htri : |g.hgt a z| ≤ |g.hgt (g.fold z) z| + (g.hgt a z - g.hgt (g.fold z) z) := by
        have := abs_add_le (g.hgt (g.fold z) z) (g.hgt a z - g.hgt (g.fold z) z)
        simpa [add_sub_cancel, abs_of_nonneg h0] using this
      have hcz := fc.fb.hC_z_pos
      have hsq1 : r_h2 ^ 2 ≤ r_h2 := by nlinarith only [hr_h2, hr1]
      dsimp only [K_h]
      nlinarith only [htri, hmin_le, hz.le, hquad, hsq, hsq1, hcz, hC_f]
    have hv_rq : ‖v‖ < r_q := by
      have hv_le : ‖v‖ ≤ |g.hgt a z| + ‖z‖ :=
        (norm_add_le _ _).trans_eq (by rw [FoldExit.Spectral.norm_flat])
      have : (K_h + 1) * r_h2 < r_q := by
        have h1 : (K_h + 2) * r_h2 ≤ r_q := by
          have := (le_div_iff₀ (by positivity : 0 < K_h + 2)).mp hr_v; linarith only [this]
        linarith only [h1, hr_h2]
      linarith only [hv_le, hh_le, hz, this]
    have hV_in : inside n g v := hsp.1
    have ha_gp : |a| < gp.A_g := lt_of_lt_of_le (by linarith only [ha_A, fc.hA_eq, fc.fb.hA₀_pos] : |a| < fc.fb.A₀) fc.fb.hA₀_le
    have hv_gp : ‖v‖ < gp.V_g := lt_of_lt_of_le (by have h1 : ‖v‖ < fc.V_c := hV_in.2.1; linarith only [h1, fc.hV_eq, fc.fb.hV₀_pos] : ‖v‖ < fc.fb.V₀) fc.fb.hV₀_le
    have hu_rq : ‖u‖ < r_q := by
      have hvR : ‖v‖ < gp.R_g := lt_of_lt_of_le hv_gp gp.hV_le_R
      have hQv : Q v = z := by
        ext j; simp only [v, Q_apply, lp.coeFn_add, Pi.add_apply, flat_apply]
        by_cases hj : j = 0 <;> simp [hj, show z 0 = 0 from hz0]
      have hu_le : ‖u‖ ≤ |a| + gp.C_v * ‖z‖ := by
        change ‖flat a + graphFluct p fc.fb.hL gp n a v‖ ≤ _
        refine (norm_add_le _ _).trans ?_
        rw [FoldExit.Spectral.norm_flat]
        exact add_le_add le_rfl (by rw [← hQv]; exact norm_graphFluct_le_Q fc.fb.hL gp n a hvR)
      have : (1 + gp.C_v) * r_h2 < r_q := by
        have h1 : (2 + gp.C_v) * r_h2 ≤ r_q := by
          have := (le_div_iff₀ (by have := gp.hC_v_pos; positivity : 0 < 2 + gp.C_v)).mp hr_u; linarith only [this]
        linarith only [h1, hr_h2]
      have := gp.hC_v_pos
      nlinarith only [hu_le, ha, hz, this, ‹(1 + gp.C_v) * r_h2 < r_q›]
    refine ⟨ha_A, hz_Z, hV_in, hu_rq, hv_rq, ?_, ha_gp, hv_gp⟩
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right]; exact max_lt hu_rq hv_rq
  -- Projected derivative helpers:
  let FuP : X × X → X →L[ℝ] X := fun q => (projCLM n).comp ((DF0 q).comp (ContinuousLinearMap.inl ℝ X X))
  let Fv1P : X × X → X := fun q => projCLM n (DF0 q (0, flat 1))
  have hFuP_bd : ∀ q : X × X, dist q (0, 0) < r_q → ‖FuP q‖ ≤ μ p 1 / 16 := fun q hq =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_projCLM_le'' n) (norm_nonneg _)).trans
        (by rw [one_mul]; exact (hball hq).1))
  have hFv1P_bd : ∀ q : X × X, dist q (0, 0) < r_q → ‖Fv1P q - flat (-1)‖ ≤ 1 / 4 := fun q hq => by
    have hpf : projCLM n (flat (-1)) = flat (-1) := by
      rw [projCLM_eq_proj]; ext j; simp only [proj_apply, flat_apply]
      by_cases hj : j = 0
      · subst hj; by_cases hn : n = 0 <;> simp [hn, Nat.pos_of_ne_zero]
      · simp [hj]
    have : Fv1P q - flat (-1) = projCLM n (DF0 q (0, flat 1) - flat (-1)) := by
      dsimp only [Fv1P]; rw [map_sub, hpf]
    rw [this]
    exact ((projCLM n).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (norm_projCLM_le'' n) (norm_nonneg _)).trans
        (by rw [one_mul]; exact (hball hq).2.1))
  -- First derivative of `(a ↦ (u(a, z), v(a, z)))`:
  have hcurve_d12 := hgt_curve_d12 fc n hM₂ hD2_bd hball hmem hFuP_bd hFv1P_bd
  -- Lipschitz bound on `q(a, z) = (g.U a (flat (g.hgt a z) + z), flat (g.hgt a z) + z)`:
  have hq_lip : ‖(g.U a₁ (flat (g.hgt a₁ z₁) + z₁), flat (g.hgt a₁ z₁) + z₁) -
      (g.U a₂ (flat (g.hgt a₂ z₂) + z₂), flat (g.hgt a₂ z₂) + z₂)‖ ≤
      L_γ * (|a₁ - a₂| + ‖z₁ - z₂‖) := by
    let γ : ℝ → X → X × X := fun a z => (g.U a (flat (g.hgt a z) + z), flat (g.hgt a z) + z)
    -- Step A: vary `a` at fixed `z₁`:
    have hstep_a : ‖γ a₁ z₁ - γ a₂ z₁‖ ≤ max (1 + B_w1) B_h1 * |a₁ - a₂| := by
      have h1 := norm_sub_le_of_left_deriv (f := fun b => γ b z₁)
        (f' := fun b => (flat 1 + deriv (fun s => Q (g.U s (flat (g.hgt s z₁) + z₁))) b,
          flat (deriv (fun s => g.hgt s z₁) b)))
        (a := min a₁ a₂) (b := max a₁ a₂) (M := B_q1) min_le_max (by dsimp only [B_q1]; positivity)
        (fun b hb => by
          have hb_lt : |b| < r_h2 := abs_lt.mpr
            ⟨by linarith [hb.1, lt_min (abs_lt.mp ha₁).1 (abs_lt.mp ha₂).1],
             by linarith [hb.2, max_lt (abs_lt.mp ha₁).2 (abs_lt.mp ha₂).2]⟩
          obtain ⟨hb_A, hz_Z, hV_in, _, _, _, _, hv_gp⟩ := hmem b z₁ hb_lt hzp₁ hz0₁ hz₁
          have hh_c := (ContDiffAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun s : ℝ => (s, z₁)) b
            (chart_hgt_contDiffAt fc n (by linarith only [hb_A, fc.hA_eq, fc.fb.hA₀_pos]) hz_Z)
            (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
          have hv_c : ContinuousAt (fun s => flat (g.hgt s z₁) + z₁) b :=
            (Geometry.flatCLM.continuous.continuousAt.comp hh_c).add continuousAt_const
          have hu_c : ContinuousAt (fun s => g.U s (flat (g.hgt s z₁) + z₁)) b :=
            ContinuousAt.comp (g := fun q : ℝ × X => g.U q.1 q.2)
              (f := fun s : ℝ => (s, flat (g.hgt s z₁) + z₁))
              (contDiffAt_graphU_five hL gp n b (lt_of_lt_of_le hv_gp gp.hV_le_R)).continuousAt
              (continuousAt_id.prodMk hv_c)
          exact (hu_c.prodMk hv_c).continuousWithinAt)
        (fun b hb => by
          have hb_lt : |b| < r_h2 := abs_lt.mpr
            ⟨by linarith [hb.1, lt_min (abs_lt.mp ha₁).1 (abs_lt.mp ha₂).1],
             by linarith [hb.2, max_lt (abs_lt.mp ha₁).2 (abs_lt.mp ha₂).2]⟩
          obtain ⟨hb_A, hz_Z, _, _, _, _, ha_gp, hv_gp⟩ := hmem b z₁ hb_lt hzp₁ hz0₁ hz₁
          have hh_cd := (ContDiffAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun s : ℝ => (s, z₁)) b
            (chart_hgt_contDiffAt fc n (by linarith only [hb_A, fc.hA_eq, fc.fb.hA₀_pos]) hz_Z)
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
          have hv_d := (Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt b hh_cd.hasDerivAt).add_const z₁
          have hu_cd := (ContDiffAt.comp (g := fun q : ℝ × X => g.U q.1 q.2)
            (f := fun s : ℝ => (s, flat (g.hgt s z₁) + z₁)) b
            (contDiffAt_graphU_five hL gp n b (lt_of_lt_of_le hv_gp gp.hV_le_R))
            (contDiffAt_id.prodMk ((Geometry.flatCLM.contDiff.contDiffAt.comp b
              (ContDiffAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun s : ℝ => (s, z₁)) b
                (chart_hgt_contDiffAt fc n (by linarith only [hb_A, fc.hA_eq, fc.fb.hA₀_pos]) hz_Z)
                (contDiffAt_id.prodMk contDiffAt_const))).add contDiffAt_const))).differentiableAt (by norm_num)
          have hQ_d := QCLM.hasFDerivAt.comp_hasDerivAt b hu_cd.hasDerivAt
          have hsp_ev : (fun s => g.U s (flat (g.hgt s z₁) + z₁)) =ᶠ[𝓝 b]
              fun s => flat s + Q (g.U s (flat (g.hgt s z₁) + z₁)) := by
            filter_upwards [(continuous_abs.continuousAt (x := b)).eventually (gt_mem_nhds ha_gp),
              hv_d.continuousAt.eventually (continuous_norm.continuousAt.eventually (gt_mem_nhds hv_gp))] with s hs hsv
            have hs_avg := avg_graphU hL gp n s (lt_of_lt_of_le hsv gp.hV_le_R)
            change avg (g.U s (flat (g.hgt s z₁) + z₁)) = s at hs_avg
            ext j; simp only [lp.coeFn_add, Pi.add_apply, Q_apply, flat_apply]
            by_cases hj : j = 0
            · subst hj; simp only [↓reduceIte, add_zero]; exact hs_avg
            · simp [hj]
          have hu_d : HasDerivAt (fun s => g.U s (flat (g.hgt s z₁) + z₁))
              (flat 1 + deriv (fun s => Q (g.U s (flat (g.hgt s z₁) + z₁))) b) b := by
            have hQ_d' : HasDerivAt (fun s => Q (g.U s (flat (g.hgt s z₁) + z₁)))
                (deriv (fun s => Q (g.U s (flat (g.hgt s z₁) + z₁))) b) b := by
              have h1 := hQ_d
              have heqQ : (QCLM ∘ (fun q : ℝ × X => g.U q.1 q.2) ∘ fun s => (s, flat (g.hgt s z₁) + z₁)) =
                  fun s => Q (g.U s (flat (g.hgt s z₁) + z₁)) := funext fun s => QCLM_eq_Q _
              rw [heqQ] at h1
              exact h1.deriv ▸ h1
            exact ((Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt b (hasDerivAt_id b)).add hQ_d').congr_of_eventuallyEq hsp_ev
          exact (hu_d.prodMk hv_d).hasDerivWithinAt)
        (fun b hb => by
          have hb_lt : |b| < r_h2 := abs_lt.mpr
            ⟨by linarith [hb.1, lt_min (abs_lt.mp ha₁).1 (abs_lt.mp ha₂).1],
             by linarith [hb.2, max_lt (abs_lt.mp ha₁).2 (abs_lt.mp ha₂).2]⟩
          exact (hcurve_d12 b z₁ hb_lt hzp₁ hz0₁ hz₁).2.2.2.2.2.2.2.2.1)
      rcases le_total a₁ a₂ with hle | hle
      · rw [min_eq_left hle, max_eq_right hle, norm_sub_rev] at h1
        rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      · rw [min_eq_right hle, max_eq_left hle] at h1
        rwa [abs_of_nonneg (sub_nonneg.mpr hle)]
    -- Step B: vary `z` along `z(t) = z₁ + t • (z₂ - z₁)` at fixed `a₂`:
    have hstep_z : ‖γ a₂ z₁ - γ a₂ z₂‖ ≤ max B_wz (B_hz + 1) * ‖z₁ - z₂‖ :=
      hgt_step_z fc n hM₁ hball hmem hFuP_bd hFv1P_bd ha₂ hzp₁ hz0₁ hz₁ hzp₂ hz0₂ hz₂
    have htri := norm_add_le (γ a₁ z₁ - γ a₂ z₁) (γ a₂ z₁ - γ a₂ z₂)
    rw [sub_add_sub_cancel] at htri
    have hL1 : max (1 + B_w1) B_h1 ≤ L_γ := le_max_left _ _
    have hL2 : max B_wz (B_hz + 1) ≤ L_γ := le_max_right _ _
    have hLγ_nn : 0 ≤ L_γ := by positivity
    calc ‖γ a₁ z₁ - γ a₂ z₂‖
        ≤ L_γ * |a₁ - a₂| + L_γ * ‖z₁ - z₂‖ :=
          htri.trans (add_le_add (hstep_a.trans (mul_le_mul_of_nonneg_right hL1 (abs_nonneg _)))
            (hstep_z.trans (mul_le_mul_of_nonneg_right hL2 (norm_nonneg _))))
      _ = L_γ * (|a₁ - a₂| + ‖z₁ - z₂‖) := by ring
  -- Apply `hgt_solve_lip` to `q₁` and `q₂`!
  set q₀₁ := (g.U a₁ (flat (g.hgt a₁ z₁) + z₁), flat (g.hgt a₁ z₁) + z₁)
  set q₀₂ := (g.U a₂ (flat (g.hgt a₂ z₂) + z₂), flat (g.hgt a₂ z₂) + z₂)
  obtain ⟨_, _, _, _, _, hq1_rq, _, _⟩ := hmem a₁ z₁ ha₁ hzp₁ hz0₁ hz₁
  obtain ⟨_, _, _, _, _, hq2_rq, _, _⟩ := hmem a₂ z₂ ha₂ hzp₂ hz0₂ hz₂
  obtain ⟨hw1₁_0, hw2₁_0, ha1₁, hl1₁, ha2₁, hl2₁, _, _, hq1₁_B, _, _⟩ := hcurve_d12 a₁ z₁ ha₁ hzp₁ hz0₁ hz₁
  obtain ⟨hw1₂_0, hw2₂_0, ha1₂, hl1₂, ha2₂, hl2₂, hw1₂_B, hh1₂_B, hq1₂_B, hw2₂_B, hh2₂_B⟩ := hcurve_d12 a₂ z₂ ha₂ hzp₂ hz0₂ hz₂
  change ‖deriv (fun b => Q (g.U b (flat (g.hgt b z₂) + z₂))) a₂‖ ≤ B_w1 at hw1₂_B
  change |deriv (fun b => g.hgt b z₂) a₂| ≤ B_h1 at hh1₂_B
  change ‖iteratedDeriv 2 (fun b => Q (g.U b (flat (g.hgt b z₂) + z₂))) a₂‖ ≤ B_w2 at hw2₂_B
  change |iteratedDeriv 2 (fun b => g.hgt b z₂) a₂| ≤ B_h2 at hh2₂_B
  have hd_q : ‖q₀₁ - q₀₂‖ ≤ L_γ * (|a₁ - a₂| + ‖z₁ - z₂‖) := hq_lip
  have hDF_sub : ‖DF0 q₀₁ - DF0 q₀₂‖ ≤ L_DF * (|a₁ - a₂| + ‖z₁ - z₂‖) := by
    have hcvx : Convex ℝ (Metric.ball ((0 : X), (0 : X)) r_q) := convex_ball _ _
    have hm := hcvx.norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => (hball (Metric.mem_ball.mp hq)).2.2.2.1)
      (fun q hq => hD2_bd q (hball (Metric.mem_ball.mp hq)).2.2.2.2)
      (Metric.mem_ball.mpr hq2_rq) (Metric.mem_ball.mpr hq1_rq)
    exact hm.trans ((mul_le_mul_of_nonneg_left hd_q hM₂.le).trans_eq (by dsimp only [L_DF]; ring))
  have hD2_sub : ‖D2F0 q₀₁ - D2F0 q₀₂‖ ≤ L_D2 * (|a₁ - a₂| + ‖z₁ - z₂‖) := by
    have hl := hD2_lip q₀₁ (hball hq1_rq).2.2.2.2 q₀₂ (hball hq2_rq).2.2.2.2
    exact hl.trans ((mul_le_mul_of_nonneg_left hd_q hM₃.le).trans_eq (by dsimp only [L_D2]; ring))
  have hFu_sub : ‖FuP q₀₁ - FuP q₀₂‖ ≤ L_DF * (|a₁ - a₂| + ‖z₁ - z₂‖) := by
    have heq : FuP q₀₁ - FuP q₀₂ = (projCLM n).comp ((DF0 q₀₁ - DF0 q₀₂).comp (ContinuousLinearMap.inl ℝ X X)) :=
      ContinuousLinearMap.ext fun y => by simp [FuP, ContinuousLinearMap.comp_apply, sub_apply]
    have hinl : ‖ContinuousLinearMap.inl ℝ X X‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      simp [Prod.norm_def]
    rw [heq]
    calc _ ≤ ‖projCLM n‖ * (‖DF0 q₀₁ - DF0 q₀₂‖ * ‖ContinuousLinearMap.inl ℝ X X‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖DF0 q₀₁ - DF0 q₀₂‖ * 1) := by gcongr; exact norm_projCLM_le'' n
      _ = ‖DF0 q₀₁ - DF0 q₀₂‖ := by ring
      _ ≤ _ := hDF_sub
  have hFv_sub : ‖Fv1P q₀₁ - Fv1P q₀₂‖ ≤ L_DF * (|a₁ - a₂| + ‖z₁ - z₂‖) := by
    have heq : Fv1P q₀₁ - Fv1P q₀₂ = projCLM n ((DF0 q₀₁ - DF0 q₀₂) (0, flat 1)) := by
      dsimp only [Fv1P]; rw [← map_sub]; rfl
    rw [heq]
    calc _ ≤ ‖projCLM n‖ * (‖DF0 q₀₁ - DF0 q₀₂‖ * ‖((0 : X), flat 1)‖) :=
          ((projCLM n).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((DF0 _ - DF0 _).le_opNorm _) (norm_nonneg _))
      _ ≤ 1 * (‖DF0 q₀₁ - DF0 q₀₂‖ * 1) := by
          have hn : ‖((0 : X), flat 1)‖ = 1 := by simp [Prod.norm_def, FoldExit.Spectral.norm_flat]
          rw [hn]; gcongr; exact norm_projCLM_le'' n
      _ = ‖DF0 q₀₁ - DF0 q₀₂‖ := by ring
      _ ≤ _ := hDF_sub
  have hr1_sub : ‖(-FuP q₀₁ (flat 1)) - (-FuP q₀₂ (flat 1))‖ ≤ L_DF * (|a₁ - a₂| + ‖z₁ - z₂‖) := by
    rw [show (-FuP q₀₁ (flat 1)) - (-FuP q₀₂ (flat 1)) = -(FuP q₀₁ - FuP q₀₂) (flat 1) by
      simp only [sub_apply]; abel, norm_neg]
    exact ((FuP q₀₁ - FuP q₀₂).le_opNorm _).trans
      (by rw [FoldExit.Spectral.norm_flat, abs_one, mul_one]; exact hFu_sub)
  have ⟨hw1_lip, hh1_lip⟩ := hgt_solve_lip hL hw1₁_0 hw1₂_0
    (hFuP_bd q₀₁ hq1_rq) (hFuP_bd q₀₂ hq2_rq) (hFv1P_bd q₀₁ hq1_rq) (hFv1P_bd q₀₂ hq2_rq)
    ha1₁ ha1₂ hl1₁ hl1₂
  set dd := |a₁ - a₂| + ‖z₁ - z₂‖
  have hdd_nn : 0 ≤ dd := by positivity
  have hFu_d : ‖FuP q₀₁ - FuP q₀₂‖ ≤ L_DF * dd := hFu_sub
  have hFv_d : ‖Fv1P q₀₁ - Fv1P q₀₂‖ ≤ L_DF * dd := hFv_sub
  have hr1_d : ‖(-FuP q₀₁ (flat 1)) - (-FuP q₀₂ (flat 1))‖ ≤ L_DF * dd := hr1_sub
  have hw1_sub : ‖deriv (fun b => Q (g.U b (flat (g.hgt b z₁) + z₁))) a₁ -
      deriv (fun b => Q (g.U b (flat (g.hgt b z₂) + z₂))) a₂‖ ≤ L_w1 * dd := by
    have ht : ‖FuP q₀₁ - FuP q₀₂‖ * ‖deriv (fun b => Q (g.U b (flat (g.hgt b z₂) + z₂))) a₂‖ +
        |deriv (fun b => g.hgt b z₂) a₂| * ‖Fv1P q₀₁ - Fv1P q₀₂‖ +
        ‖(-FuP q₀₁ (flat 1)) - (-FuP q₀₂ (flat 1))‖ ≤ (L_DF * B_w1 + B_h1 * L_DF + L_DF) * dd := by
      have t1 := mul_le_mul hFu_d hw1₂_B (norm_nonneg _) (by positivity)
      have t2 := mul_le_mul hh1₂_B hFv_d (norm_nonneg _) (by positivity)
      linarith only [t1, t2, hr1_d]
    refine hw1_lip.trans ?_
    have hmul := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (4 / 3 : ℝ) * K_w)
    dsimp only [L_w1] at hmul ⊢; linarith only [hmul]
  have hh1_sub : |deriv (fun b => g.hgt b z₁) a₁ - deriv (fun b => g.hgt b z₂) a₂| ≤ L_h1 * dd := by
    refine hh1_lip.trans ?_
    have t1 := mul_le_mul_of_nonneg_left hw1_sub (by positivity : 0 ≤ μ p 1 / 16)
    have t2 := mul_le_mul hFu_d hw1₂_B (norm_nonneg _) (by positivity)
    have t3 := mul_le_mul hh1₂_B hFv_d (norm_nonneg _) (by positivity)
    have hsum : ‖-FuP q₀₁ (flat 1) - -FuP q₀₂ (flat 1)‖ +
        μ p 1 / 16 * ‖deriv (fun b => Q (g.U b (flat (g.hgt b z₁) + z₁))) a₁ -
          deriv (fun b => Q (g.U b (flat (g.hgt b z₂) + z₂))) a₂‖ +
        ‖FuP q₀₁ - FuP q₀₂‖ * ‖deriv (fun b => Q (g.U b (flat (g.hgt b z₂) + z₂))) a₂‖ +
        |deriv (fun b => g.hgt b z₂) a₂| * ‖Fv1P q₀₁ - Fv1P q₀₂‖ ≤
        (L_DF + μ p 1 / 16 * L_w1 + L_DF * B_w1 + B_h1 * L_DF) * dd := by
      linarith only [hr1_d, t1, t2, t3]
    exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by dsimp only [L_h1]; ring)
  set q₁₁ := (flat 1 + deriv (fun b => Q (g.U b (flat (g.hgt b z₁) + z₁))) a₁, flat (deriv (fun b => g.hgt b z₁) a₁))
  set q₁₂ := (flat 1 + deriv (fun b => Q (g.U b (flat (g.hgt b z₂) + z₂))) a₂, flat (deriv (fun b => g.hgt b z₂) a₂))
  have hq1_sub : ‖q₁₁ - q₁₂‖ ≤ L_q1 * dd := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change ‖(flat 1 + _) - (flat 1 + _)‖ ≤ _; rw [add_sub_add_left_eq_sub]
      exact hw1_sub.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdd_nn)
    · change ‖flat (deriv (fun b => g.hgt b z₁) a₁) - flat (deriv (fun b => g.hgt b z₂) a₂)‖ ≤ _
      rw [show flat (deriv (fun b => g.hgt b z₁) a₁) - flat (deriv (fun b => g.hgt b z₂) a₂) =
          flat (deriv (fun b => g.hgt b z₁) a₁ - deriv (fun b => g.hgt b z₂) a₂) by
        ext j; by_cases hj : j = 0 <;> simp [flat_apply, hj], FoldExit.Spectral.norm_flat]
      exact hh1_sub.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hdd_nn)
  have hr2_sub : ‖(-projCLM n (D2F0 q₀₁ q₁₁ q₁₁)) - (-projCLM n (D2F0 q₀₂ q₁₂ q₁₂))‖ ≤ L_r2 * dd := by
    rw [show (-projCLM n (D2F0 q₀₁ q₁₁ q₁₁)) - (-projCLM n (D2F0 q₀₂ q₁₂ q₁₂)) =
        -projCLM n ((D2F0 q₀₁ - D2F0 q₀₂) q₁₁ q₁₁ + D2F0 q₀₂ (q₁₁ - q₁₂) q₁₁ + D2F0 q₀₂ q₁₂ (q₁₁ - q₁₂)) by
      have hlin : (D2F0 q₀₁ - D2F0 q₀₂) q₁₁ q₁₁ + D2F0 q₀₂ (q₁₁ - q₁₂) q₁₁ + D2F0 q₀₂ q₁₂ (q₁₁ - q₁₂) =
          D2F0 q₀₁ q₁₁ q₁₁ - D2F0 q₀₂ q₁₂ q₁₂ := by simp only [sub_apply, map_sub]; abel
      rw [hlin, map_sub]; abel, norm_neg]
    refine ((projCLM n).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (norm_projCLM_le'' n) (norm_nonneg _)).trans ?_)
    rw [one_mul]
    have t1 : ‖(D2F0 q₀₁ - D2F0 q₀₂) q₁₁ q₁₁‖ ≤ L_D2 * B_q1 ^ 2 * dd := by
      calc _ ≤ ‖(D2F0 q₀₁ - D2F0 q₀₂) q₁₁‖ * ‖q₁₁‖ := ((D2F0 q₀₁ - D2F0 q₀₂) q₁₁).le_opNorm q₁₁
        _ ≤ (‖D2F0 q₀₁ - D2F0 q₀₂‖ * ‖q₁₁‖) * ‖q₁₁‖ := mul_le_mul_of_nonneg_right ((D2F0 q₀₁ - D2F0 q₀₂).le_opNorm q₁₁) (norm_nonneg _)
        _ ≤ ((L_D2 * dd) * B_q1) * B_q1 := mul_le_mul (mul_le_mul hD2_sub hq1₁_B (norm_nonneg _) (by positivity)) hq1₁_B (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have t2 : ‖D2F0 q₀₂ (q₁₁ - q₁₂) q₁₁‖ ≤ M₂ * B_q1 * L_q1 * dd := by
      calc _ ≤ ‖D2F0 q₀₂ (q₁₁ - q₁₂)‖ * ‖q₁₁‖ := (D2F0 q₀₂ (q₁₁ - q₁₂)).le_opNorm q₁₁
        _ ≤ (‖D2F0 q₀₂‖ * ‖q₁₁ - q₁₂‖) * ‖q₁₁‖ := mul_le_mul_of_nonneg_right ((D2F0 q₀₂).le_opNorm _) (norm_nonneg _)
        _ ≤ (M₂ * (L_q1 * dd)) * B_q1 := mul_le_mul (mul_le_mul (hD2_bd q₀₂ (hball hq2_rq).2.2.2.2) hq1_sub (norm_nonneg _) hM₂.le) hq1₁_B (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have t3 : ‖D2F0 q₀₂ q₁₂ (q₁₁ - q₁₂)‖ ≤ M₂ * B_q1 * L_q1 * dd := by
      calc _ ≤ ‖D2F0 q₀₂ q₁₂‖ * ‖q₁₁ - q₁₂‖ := (D2F0 q₀₂ q₁₂).le_opNorm _
        _ ≤ (‖D2F0 q₀₂‖ * ‖q₁₂‖) * ‖q₁₁ - q₁₂‖ := mul_le_mul_of_nonneg_right ((D2F0 q₀₂).le_opNorm _) (norm_nonneg _)
        _ ≤ (M₂ * B_q1) * (L_q1 * dd) := mul_le_mul (mul_le_mul (hD2_bd q₀₂ (hball hq2_rq).2.2.2.2) hq1₂_B (norm_nonneg _) hM₂.le) hq1_sub (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have htri := (norm_add_le ((D2F0 q₀₁ - D2F0 q₀₂) q₁₁ q₁₁ + D2F0 q₀₂ (q₁₁ - q₁₂) q₁₁) (D2F0 q₀₂ q₁₂ (q₁₁ - q₁₂))).trans
      (add_le_add (norm_add_le ((D2F0 q₀₁ - D2F0 q₀₂) q₁₁ q₁₁) (D2F0 q₀₂ (q₁₁ - q₁₂) q₁₁)) le_rfl)
    dsimp only [L_r2]; linarith only [htri, t1, t2, t3]
  have ⟨hw2_lip, hh2_lip⟩ := hgt_solve_lip hL hw2₁_0 hw2₂_0
    (hFuP_bd q₀₁ hq1_rq) (hFuP_bd q₀₂ hq2_rq) (hFv1P_bd q₀₁ hq1_rq) (hFv1P_bd q₀₂ hq2_rq)
    ha2₁ ha2₂ hl2₁ hl2₂
  have hw2_sub : ‖iteratedDeriv 2 (fun b => Q (g.U b (flat (g.hgt b z₁) + z₁))) a₁ -
      iteratedDeriv 2 (fun b => Q (g.U b (flat (g.hgt b z₂) + z₂))) a₂‖ ≤ L_w2 * dd := by
    have ht : ‖FuP q₀₁ - FuP q₀₂‖ * ‖iteratedDeriv 2 (fun b => Q (g.U b (flat (g.hgt b z₂) + z₂))) a₂‖ +
        |iteratedDeriv 2 (fun b => g.hgt b z₂) a₂| * ‖Fv1P q₀₁ - Fv1P q₀₂‖ +
        ‖(-projCLM n (D2F0 q₀₁ q₁₁ q₁₁)) - (-projCLM n (D2F0 q₀₂ q₁₂ q₁₂))‖ ≤
        (L_DF * B_w2 + B_h2 * L_DF + L_r2) * dd := by
      have t1 := mul_le_mul hFu_d hw2₂_B (norm_nonneg _) (by positivity)
      have t2 := mul_le_mul hh2₂_B hFv_d (norm_nonneg _) (by positivity)
      linarith only [t1, t2, hr2_sub]
    refine hw2_lip.trans ?_
    have hmul := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (4 / 3 : ℝ) * K_w)
    dsimp only [L_w2] at hmul ⊢; linarith only [hmul]
  refine hh2_lip.trans ?_
  have t1 := mul_le_mul_of_nonneg_left hw2_sub (by positivity : 0 ≤ μ p 1 / 16)
  have t2 := mul_le_mul hFu_d hw2₂_B (norm_nonneg _) (by positivity)
  have t3 := mul_le_mul hh2₂_B hFv_d (norm_nonneg _) (by positivity)
  have hsum : ‖-projCLM n (D2F0 q₀₁ q₁₁ q₁₁) - -projCLM n (D2F0 q₀₂ q₁₂ q₁₂)‖ +
      μ p 1 / 16 * ‖iteratedDeriv 2 (fun b => Q (g.U b (flat (g.hgt b z₁) + z₁))) a₁ -
        iteratedDeriv 2 (fun b => Q (g.U b (flat (g.hgt b z₂) + z₂))) a₂‖ +
      ‖FuP q₀₁ - FuP q₀₂‖ * ‖iteratedDeriv 2 (fun b => Q (g.U b (flat (g.hgt b z₂) + z₂))) a₂‖ +
      |iteratedDeriv 2 (fun b => g.hgt b z₂) a₂| * ‖Fv1P q₀₁ - Fv1P q₀₂‖ ≤
      (L_r2 + μ p 1 / 16 * L_w2 + L_DF * B_w2 + B_h2 * L_DF) * dd := by
    linarith only [hr2_sub, t1, t2, t3]
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by dsimp only [L_h2]; ring)

end FoldExit.Incoming
