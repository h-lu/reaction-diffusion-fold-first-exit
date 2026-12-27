module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.Bridge
public import Solution.PDE.Mild
public import Solution.Incoming.Elliptic
public import Solution.Incoming.CoupledPDE
import all Mathlib.Basic.Real.Basic

public section

/-! # Tracking Utilities: Variable-Kernel Gronwall, Shifted Mild Identity, and `F` Expansion

- `gronwall_var_kernel`: variable-kernel 1D FTC Gronwall inequality
- `mild_shift`: shifting a mild solution by a constant scalar `m • y`
- `fderiv_F_u_flat`: `D_u F(flat a, flat b) w = f_u(a, b, 0) • w`
- `H_u_quad_bound`: `|H_u(a, b, 0)| ≤ C_H * (a² + |b|)` from `admissible p`
- `F_diff_shift_bound`: constant-shift remainder bound for `F(U + w, v) - F(U, v) - m_c • w`
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff NNReal

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

private lemma hasDerivAt_prim_Ioo {f : ℝ → ℝ} {a b t : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ r in a..s, f r) (f t) t := by
  have hi : IntervalIntegrable f volume a t :=
    (hf.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hmeas : StronglyMeasurableAtFilter f (𝓝 t) volume := by
    have h := (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
      (μ := volume) isOpen_Ioo.measurableSet t
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht)] at h
  exact intervalIntegral.integral_hasDerivAt_right hi hmeas (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))

private lemma continuousOn_prim_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun s => ∫ r in a..s, f r) (Icc a b) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (show IntegrableOn f (uIcc a b) volume by rw [uIcc_of_le hab]; exact hf.integrableOn_Icc)
  rwa [uIcc_of_le hab] at h

/-- Variable-kernel 1D FTC Gronwall inequality on `[a, b]`. -/
lemma gronwall_var_kernel {u g k : ℝ → ℝ} {a b A : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hk : ContinuousOn k (Icc a b)) (hk_nn : ∀ t ∈ Icc a b, 0 ≤ k t)
    (hle : ∀ t ∈ Icc a b, u t ≤ A + (∫ s in a..t, g s) + ∫ s in a..t, k s * u s) :
    ∀ t ∈ Icc a b, u t ≤ Real.exp (∫ s in a..t, k s) * A +
      ∫ s in a..t, Real.exp (∫ r in s..t, k r) * g s := by
  let K : ℝ → ℝ := fun t => ∫ r in a..t, k r
  let H : ℝ → ℝ := fun t => A + (∫ s in a..t, g s) + ∫ s in a..t, k s * u s
  let W : ℝ → ℝ := fun t => Real.exp (-K t) * H t
  have hK_c : ContinuousOn K (Icc a b) := continuousOn_prim_Icc hab hk
  have hK_d : ∀ t ∈ Ioo a b, HasDerivAt K (k t) t := fun t ht => hasDerivAt_prim_Ioo hk ht
  have hH_d : ∀ t ∈ Ioo a b, HasDerivAt H (g t + k t * u t) t := fun t ht =>
    ((hasDerivAt_prim_Ioo hg ht).const_add A).add (hasDerivAt_prim_Ioo (hk.mul hu) ht)
  have hW_c : ContinuousOn W (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hK_c.neg).mul
      ((continuousOn_const.add (continuousOn_prim_Icc hab hg)).add (continuousOn_prim_Icc hab (hk.mul hu)))
  have hW_d : ∀ t ∈ Ioo a b, HasDerivAt W (Real.exp (-K t) * (g t + k t * (u t - H t))) t := fun t ht => by
    have he : HasDerivAt (fun s => Real.exp (-K s)) (-k t * Real.exp (-K t)) t := by
      refine ((hK_d t ht).neg.exp).congr_deriv ?_
      change Real.exp (-K t) * (-k t) = -k t * Real.exp (-K t); ring
    exact (he.mul (hH_d t ht)).congr_deriv (by ring)
  let eg : ℝ → ℝ := fun s => Real.exp (-K s) * g s
  have heg_c : ContinuousOn eg (Icc a b) := (Real.continuous_exp.comp_continuousOn hK_c.neg).mul hg
  intro t ht
  let Φ : ℝ → ℝ := fun s => W s - ∫ r in a..s, eg r
  have hΦ_c : ContinuousOn Φ (Icc a t) :=
    (hW_c.mono (Icc_subset_Icc_right ht.2)).sub
      (continuousOn_prim_Icc ht.1 (heg_c.mono (Icc_subset_Icc_right ht.2)))
  have hΦ_d : ∀ s ∈ Ioo a t, HasDerivAt Φ (Real.exp (-K s) * (k s * (u s - H s))) s := fun s hs => by
    have hI : s ∈ Ioo a b := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    exact ((hW_d s hI).sub (hasDerivAt_prim_Ioo heg_c hI)).congr_deriv (by dsimp only [eg]; ring)
  have hΦ_anti : AntitoneOn Φ (Icc a t) := antitoneOn_of_deriv_nonpos (convex_Icc a t) hΦ_c
    (fun s hs => by rw [interior_Icc] at hs; exact (hΦ_d s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [interior_Icc] at hs; rw [(hΦ_d s hs).deriv]
      have hI : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos (hk_nn s hI) (sub_nonpos.mpr (hle s hI))))
  have hdiff : W t - W a ≤ ∫ s in a..t, eg s := by
    have h := hΦ_anti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
    dsimp only [Φ] at h; simp only [intervalIntegral.integral_same, sub_zero] at h; linarith
  have hWa : W a = A := by simp [W, H, K]
  rw [hWa] at hdiff
  have hHt : H t ≤ Real.exp (K t) * (A + ∫ s in a..t, eg s) := by
    have hm := mul_le_mul_of_nonneg_left (show W t ≤ A + ∫ s in a..t, eg s by linarith) (Real.exp_pos (K t)).le
    have hl : Real.exp (K t) * W t = H t := by
      dsimp only [W]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rwa [hl] at hm
  have hrew : Real.exp (K t) * (A + ∫ s in a..t, eg s) =
      Real.exp (K t) * A + ∫ s in a..t, Real.exp (∫ r in s..t, k r) * g s := by
    rw [mul_add, ← intervalIntegral.integral_const_mul]
    refine congrArg (Real.exp (K t) * A + ·) (intervalIntegral.integral_congr fun s hs => ?_)
    rw [uIcc_of_le ht.1] at hs
    change Real.exp (K t) * (Real.exp (-K s) * g s) = _
    rw [← mul_assoc, ← Real.exp_add]
    have hsub : K t + -K s = ∫ r in s..t, k r := by
      have h1 : IntervalIntegrable k volume a s :=
        (hk.mono (Icc_subset_Icc_right (hs.2.trans ht.2))).intervalIntegrable_of_Icc hs.1
      have h2 : IntervalIntegrable k volume s t :=
        (hk.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc hs.2
      dsimp only [K]; linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    rw [hsub]
  exact (hle t ht).trans (hHt.trans_eq hrew)

/-- Shift a mild solution of `y_t = Δ y + b` by a constant scalar rate `m`. -/
theorem mild_shift {p : Model} {n : ℕ} {s T m : ℝ} {y₀ : X} {b y : ℝ → X}
    (_hsT : s ≤ T)
    (hm : mild p n 1 s (Icc s T) y₀ b y)
    (hb_c : ContinuousOn b (Icc s T)) :
    ∀ t ∈ Icc s T,
      y t = Real.exp (m * (t - s)) • heat p (t - s) y₀ +
        ∫ r in s..t, Real.exp (m * (t - r)) • heat p (t - r) (b r - m • y r) := by
  intro t ht
  have hc_src : ContinuousOn (fun r => b r - m • y r) (Icc s T) :=
    hb_c.sub ((continuous_const_smul m).comp_continuousOn hm.2.1)
  have hi_shift : IntervalIntegrable (fun r => Real.exp (m * (t - r)) • heat p (t - r) (b r - m • y r)) volume s t :=
    (continuous_smul.comp_continuousOn
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.prodMk
        (continuousOn_heat_apply_pair p (continuousOn_const.sub continuousOn_id)
          (fun r (hr : r ∈ Icc s t) => sub_nonneg.mpr hr.2)
          (hc_src.mono (Icc_subset_Icc_right ht.2))))).intervalIntegrable_of_Icc ht.1
  ext j
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    heat_apply p (t - s) (sub_nonneg.mpr ht.1),
    show (∫ r in s..t, Real.exp (m * (t - r)) • heat p (t - r) (b r - m • y r)) j =
      coordCLM j (∫ r in s..t, Real.exp (m * (t - r)) • heat p (t - r) (b r - m • y r)) from rfl,
    ((coordCLM j).intervalIntegral_comp_comm hi_shift).symm]
  have hy_eq : ∀ r ∈ Icc s t, y r j = Real.exp (-μ p j * (r - s)) * y₀ j +
      Real.exp (-μ p j * r) * ∫ τ in s..r, Real.exp (μ p j * τ) * b τ j := fun r hr => by
    obtain ⟨_, hi, heq⟩ := hm.2.2 r ⟨hr.1, hr.2.trans ht.2⟩
    have hj := congrArg (coordCLM j) heq
    change y r j = (heat p (1 * (r - s)) y₀) j + coordCLM j (∫ τ in s..r, heat p (1 * (r - τ)) (b τ)) at hj
    rw [hj, one_mul, heat_apply p (r - s) (sub_nonneg.mpr hr.1),
      ← (coordCLM j).intervalIntegral_comp_comm hi]
    congr 1; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ => by
      rw [uIoc_of_le hr.1] at hτ
      change (heat p (1 * (r - τ)) (b τ)) j = _
      rw [one_mul, heat_apply p (r - τ) (sub_nonneg.mpr hτ.2), ← mul_assoc, ← Real.exp_add]
      congr 2; ring)
  have hbj_c : ContinuousOn (fun τ => Real.exp (μ p j * τ) * b τ j) (Icc s t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (((coordCLM j).continuous.comp_continuousOn (hb_c.mono (Icc_subset_Icc_right ht.2))))
  have hyj_c : ContinuousOn (fun r => y r j) (Icc s t) :=
    (coordCLM j).continuous.comp_continuousOn (hm.2.1.mono (Icc_subset_Icc_right ht.2))
  let F : ℝ → ℝ := fun r => Real.exp ((m - μ p j) * (t - r)) * y r j
  have hF_c : ContinuousOn F (Icc s t) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul hyj_c
  have hF_d : ∀ r ∈ Ioo s t, HasDerivAt F
      (Real.exp (m * (t - r)) * Real.exp (-μ p j * (t - r)) * (b r j - m * y r j)) r := fun r hr => by
    have hI : r ∈ Icc s t := ⟨hr.1.le, hr.2.le⟩
    have hprim_d := hasDerivAt_prim_Ioo hbj_c hr
    have he1 : HasDerivAt (fun x : ℝ => Real.exp (-μ p j * (x - s)) * y₀ j)
        (-μ p j * (Real.exp (-μ p j * (r - s)) * y₀ j)) r :=
      ((((hasDerivAt_id r).sub_const s).const_mul (-μ p j)).exp.mul_const (y₀ j)).congr_deriv
        (by simp only [id_eq]; ring)
    have he2 : HasDerivAt (fun x : ℝ => Real.exp (-μ p j * x)) (-μ p j * Real.exp (-μ p j * r)) r :=
      (((hasDerivAt_id r).const_mul (-μ p j)).exp).congr_deriv (by simp only [id_eq]; ring)
    have hyj_d : HasDerivAt (fun x : ℝ => y x j) (b r j - μ p j * y r j) r := by
      have h : HasDerivAt
          (fun x : ℝ => Real.exp (-μ p j * (x - s)) * y₀ j +
            Real.exp (-μ p j * x) * ∫ τ in s..x, Real.exp (μ p j * τ) * b τ j)
          (b r j - μ p j * y r j) r :=
        (he1.fun_add (he2.fun_mul hprim_d)).congr_deriv (by
          have hcan : Real.exp (-μ p j * r) * (Real.exp (μ p j * r) * b r j) = b r j := by
            rw [← mul_assoc, ← Real.exp_add, show -μ p j * r + μ p j * r = 0 by ring, Real.exp_zero, one_mul]
          rw [hy_eq r hI]; linarith [hcan])
      exact h.congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
        exact hy_eq x ⟨hx.1.le, hx.2.le⟩)
    have hfac_d : HasDerivAt (fun x : ℝ => Real.exp ((m - μ p j) * (t - x)))
        (-(m - μ p j) * Real.exp ((m - μ p j) * (t - r))) r :=
      ((((hasDerivAt_const r t).sub (hasDerivAt_id r)).const_mul (m - μ p j)).exp).congr_deriv
        (by simp only [Pi.sub_apply, id_eq]; ring)
    refine (hfac_d.fun_mul hyj_d).congr_deriv ?_
    have he_sp : Real.exp ((m - μ p j) * (t - r)) = Real.exp (m * (t - r)) * Real.exp (-μ p j * (t - r)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he_sp]; ring
  have hRHS_c : ContinuousOn (fun r => Real.exp (m * (t - r)) * Real.exp (-μ p j * (t - r)) * (b r j - m * y r j)) (Icc s t) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
      (((coordCLM j).continuous.comp_continuousOn (hb_c.mono (Icc_subset_Icc_right ht.2))).sub
        (continuousOn_const.mul hyj_c))
  have hftc : ∫ r in s..t, Real.exp (m * (t - r)) * Real.exp (-μ p j * (t - r)) * (b r j - m * y r j) =
      F t - F s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hF_c hF_d (hRHS_c.intervalIntegrable_of_Icc ht.1)
  have hI_eq : ∫ r in s..t, coordCLM j (Real.exp (m * (t - r)) • heat p (t - r) (b r - m • y r)) =
      ∫ r in s..t, Real.exp (m * (t - r)) * Real.exp (-μ p j * (t - r)) * (b r j - m * y r j) :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => by
      rw [uIoc_of_le ht.1] at hr
      change Real.exp (m * (t - r)) * (heat p (t - r) (b r - m • y r)) j = _
      rw [heat_apply p (t - r) (sub_nonneg.mpr hr.2), lp.coeFn_sub, Pi.sub_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring)
  rw [hI_eq, hftc]
  dsimp only [F]; rw [sub_self, mul_zero, Real.exp_zero, one_mul, hm.1]
  have he_sp : Real.exp ((m - μ p j) * (t - s)) = Real.exp (m * (t - s)) * Real.exp (-μ p j * (t - s)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he_sp]; ring

/-- On the homogeneous slice, `D_u F(flat a, flat b) w = f_u(a, b, 0) • w` for `proj n w = w`. -/
lemma fderiv_F_u_flat {p : Model} (hL : 0 < p.L) (n : ℕ) {a b : ℝ} {w : X}
    (hs : safe p 0 (flat a) (flat b)) (hw : proj n w = w) :
    fderiv ℝ (fun u' => F p n 0 u' (flat b)) (flat a) w =
      (fderiv ℝ p.f (a, b, 0) (1, 0, 0)) • w := by
  rw [fderiv_F_u_eq_mulX hL n hs]
  have heq : (pointwise p (fun z => fderiv ℝ p.f z (1, 0, 0)) 0 (flat a) (flat b)) =
      fun j => if j = 0 then fderiv ℝ p.f (a, b, 0) (1, 0, 0) else 0 := by
    funext j; unfold pointwise analysis; simp_rw [Spectral.value_flat, intervalIntegral.integral_const_mul]
    have h0 := integral_mode_mul_mode hL j 0
    simp_rw [mode_zero, mul_one] at h0
    have hint : ∫ x in -(p.L / 2)..(p.L / 2), mode p j x = if j = 0 then p.L else 0 := by
      have := congrArg (· * p.L) h0
      by_cases hj : j = 0 <;> simp [hj, div_mul_cancel₀ _ hL.ne'] at this ⊢ <;> linarith
    rw [hint]; by_cases hj : j = 0 <;> simp [hj, q_zero, hL.ne']
  have havg : avg (bundle (pointwise p (fun z => fderiv ℝ p.f z (1, 0, 0)) 0 (flat a) (flat b))) =
      fderiv ℝ p.f (a, b, 0) (1, 0, 0) := by
    have hm : Memℓp (pointwise p (fun z => fderiv ℝ p.f z (1, 0, 0)) 0 (flat a) (flat b)) 2 := by
      rw [heq]; refine memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) |>.mpr ?_
      refine summable_of_ne_finset_zero (s := {0}) fun j hj => by
        simp at hj; simp [hj]
    change bundle _ 0 = _; rw [bundle_apply_of_mem hm 0, heq]; simp
  have hQ0 : Q (bundle (pointwise p (fun z => fderiv ℝ p.f z (1, 0, 0)) 0 (flat a) (flat b))) = 0 := by
    have hm : Memℓp (pointwise p (fun z => fderiv ℝ p.f z (1, 0, 0)) 0 (flat a) (flat b)) 2 := by
      rw [heq]; refine memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) |>.mpr ?_
      refine summable_of_ne_finset_zero (s := {0}) fun j hj => by simp at hj; simp [hj]
    ext j; rw [Q_apply]; by_cases hj : j = 0
    · subst hj; simp
    · simp only [hj, ↓reduceIte]; rw [bundle_apply_of_mem hm j, heq]; simp [hj]
  change proj n (mulX p (bundle (pointwise p (fun z => fderiv ℝ p.f z (1, 0, 0)) 0 (flat a) (flat b))) w) = _
  have hbx : bundle (pointwise p (fun z => fderiv ℝ p.f z (1, 0, 0)) 0 (flat a) (flat b)) = flat (fderiv ℝ p.f (a, b, 0) (1, 0, 0)) := by
    have hm : Memℓp (pointwise p (fun z => fderiv ℝ p.f z (1, 0, 0)) 0 (flat a) (flat b)) 2 := by
      rw [heq]; refine memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) |>.mpr ?_
      refine summable_of_ne_finset_zero (s := {0}) fun j hj => by simp at hj; simp [hj]
    ext j; rw [bundle_apply_of_mem hm j, heq, flat_apply]
  rw [hbx, mulX_flat p hL, ← projCLM_eq_proj, map_smul, projCLM_eq_proj, hw]

/-- From `admissible p`, `|H_u(a, b, 0)| ≤ C_H * (a² + |b|)` on a small box. -/
lemma H_u_quad_bound {p : Model} (ha : admissible p) :
    ∃ r > (0 : ℝ), ∃ C_H > (0 : ℝ), ∀ a b : ℝ, |a| ≤ r → |b| ≤ r →
      |fderiv ℝ p.H (a, b, 0) (1, 0, 0)| ≤ C_H * (a ^ 2 + |b|) := by
  obtain ⟨_, _, C, hC, hev⟩ := ha
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set r := r₀ / 4
  have hr : 0 < r := by positivity
  have hreg : ∀ z : ℝ × ℝ × ℝ, ‖z‖ ≤ 2 * r → regular p z := fun z hz =>
    (hball (by rw [dist_zero_right]; dsimp only [r] at hz ⊢; linarith)).1
  have hHu0 : fderiv ℝ p.H (0, 0, 0) (1, 0, 0) = 0 := by
    have hd : HasDerivAt (fun t : ℝ => p.H (t, 0, 0)) (fderiv ℝ p.H (0, 0, 0) (1, 0, 0)) 0 :=
      ((hreg (0, 0, 0) (by simp [hr.le])).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))
    have h0 : p.H (0, 0, 0) = 0 := by
      have := (hball (by rw [dist_self]; exact hr₀)).2 le_rfl
      change |p.H (0, 0, 0)| ≤ _ at this
      simpa using this
    have hd0 : HasDerivAt (fun t : ℝ => p.H (t, 0, 0)) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (a := fun t : ℝ => C * |t| ^ 2) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr), self_mem_nhdsWithin] with t ht (hne : t ≠ 0)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        have hb := (hball (show dist (t, (0 : ℝ), (0 : ℝ)) 0 < r₀ by
          rw [dist_zero_right]; change max |t| (max |(0 : ℝ)| |(0 : ℝ)|) < r₀
          simp only [abs_zero, max_self]
          exact max_lt (by dsimp only [r] at ht; linarith) hr₀)).2 le_rfl
        simp only [mul_zero, abs_zero, zero_pow two_ne_zero, add_zero, zero_add] at hb
        rw [Real.norm_eq_abs, zero_add, h0, sub_zero, smul_eq_mul, abs_mul, abs_inv]
        calc |t|⁻¹ * |p.H (t, 0, 0)| ≤ |t|⁻¹ * (C * |t| ^ 3) :=
              mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (abs_nonneg t))
          _ = C * |t| ^ 2 := by have : |t| ≠ 0 := abs_ne_zero.mpr hne; field_simp [this]
      · have hc : Continuous (fun t : ℝ => C * |t| ^ 2) := continuous_const.mul (continuous_abs.pow 2)
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    exact hd.unique hd0
  have hHuu0 : fderiv ℝ (fun z => fderiv ℝ p.H z (1, 0, 0)) (0, 0, 0) (1, 0, 0) = 0 := by
    let φ : ℝ → ℝ := fun t => p.H (t, 0, 0)
    have h3 : (3 : WithTop ℕ∞) ≤ ∞ := by simp
    have hφ_cd : ContDiffAt ℝ 3 φ 0 := by
      have hline : ContDiffAt ℝ 3 (fun t : ℝ => (t, (0 : ℝ), (0 : ℝ))) 0 :=
        contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const)
      exact ((hreg (0, 0, 0) (by simp [hr.le])).1.of_le h3).comp (0 : ℝ) hline
    have hφ0 : φ 0 = 0 := by
      have := (hball (by rw [dist_self]; exact hr₀)).2 le_rfl
      change |p.H (0, 0, 0)| ≤ _ at this
      simpa [φ] using this
    have hφ1 : deriv φ 0 = 0 := by
      have hd : HasDerivAt φ (fderiv ℝ p.H (0, 0, 0) (1, 0, 0)) 0 :=
        ((hreg (0, 0, 0) (by simp [hr.le])).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))
      rw [hd.deriv, hHu0]
    have hφ_d2 : deriv (deriv φ) 0 = fderiv ℝ (fun z => fderiv ℝ p.H z (1, 0, 0)) (0, 0, 0) (1, 0, 0) := by
      have hev_d : deriv φ =ᶠ[𝓝 0] fun t => fderiv ℝ p.H (t, 0, 0) (1, 0, 0) := by
        filter_upwards [Metric.ball_mem_nhds 0 hr] with t ht
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        have hrt : regular p (t, 0, 0) := hreg (t, 0, 0) (by change max |t| (max 0 0) ≤ 2 * r; simp; linarith)
        have hline : HasDerivAt (fun x : ℝ => (x, (0 : ℝ), (0 : ℝ))) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) t :=
          (hasDerivAt_id t).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_const t (0 : ℝ)))
        exact ((hrt.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline).deriv
      have hd_g : DifferentiableAt ℝ (fun z => fderiv ℝ p.H z (1, 0, 0)) (0, 0, 0) :=
        (((hreg (0, 0, 0) (by simp [hr.le])).1.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
          contDiffAt_const).differentiableAt (by simp)
      have hline0 : HasDerivAt (fun x : ℝ => (x, (0 : ℝ), (0 : ℝ))) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
      have hdg_t : HasDerivAt (fun t : ℝ => fderiv ℝ p.H (t, 0, 0) (1, 0, 0))
          (fderiv ℝ (fun z => fderiv ℝ p.H z (1, 0, 0)) (0, 0, 0) (1, 0, 0)) 0 :=
        HasFDerivAt.comp_hasDerivAt (l := fun z : ℝ × ℝ × ℝ => fderiv ℝ p.H z (1, 0, 0))
          (0 : ℝ) hd_g.hasFDerivAt hline0
      exact (hdg_t.congr_of_eventuallyEq hev_d).deriv
    rw [← hφ_d2]; by_contra hne
    have hlim : Tendsto (fun t : ℝ => φ t / t ^ 2) (𝓝[>] 0) (𝓝 (deriv (deriv φ) 0 / 2)) := by
      have hcd2 : ContDiffAt ℝ 2 φ 0 := hφ_cd.of_le (by norm_num)
      have hder_c : Tendsto (fun t : ℝ => deriv φ t / t) (𝓝[>] 0) (𝓝 (deriv (deriv φ) 0)) := by
        have hd2 := ((hcd2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
          (contDiffAt_const (c := (1 : ℝ)))).differentiableAt (by norm_num)
        have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd2.hasDerivAt).mono_left
          (nhdsWithin_mono 0 (s := Ioi 0) fun _ (ht : 0 < _) => ne_of_gt ht)
        exact h.congr fun t => by simp [hφ1, smul_eq_mul, div_eq_inv_mul]
      rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨δ, hδ, hδb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hder_c ε hε
      obtain ⟨δ', hδ', hδ'b⟩ := Metric.eventually_nhds_iff.mp (hcd2.eventually (by norm_num))
      refine ⟨min δ δ', lt_min hδ hδ', fun t (ht : 0 < t) htd => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos ht] at htd
      let g : ℝ → ℝ := fun s => φ s - (deriv (deriv φ) 0 / 2) * s ^ 2
      have hg_d : ∀ s ∈ Icc 0 t, HasDerivAt g (deriv φ s - deriv (deriv φ) 0 * s) s := fun s hs => by
        have hsd : dist s 0 < δ' := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
          linarith [hs.2, lt_of_lt_of_le htd (min_le_right _ _)]
        have hd1 := ((hδ'b hsd).differentiableAt (by norm_num)).hasDerivAt
        exact (hd1.sub (((hasDerivAt_id s).pow 2).const_mul (deriv (deriv φ) 0 / 2))).congr_deriv
          (by simp only [id_eq]; ring)
      have hg_bd : ∀ s ∈ Icc 0 t, |deriv φ s - deriv (deriv φ) 0 * s| ≤ ε * s := fun s hs => by
        by_cases hs0 : s = 0
        · subst hs0; simp [hφ1]
        · have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          have h1 := hδb hsp (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hsp]
            linarith [hs.2, lt_of_lt_of_le htd (min_le_left _ _)])
          rw [Real.dist_eq] at h1
          calc |deriv φ s - deriv (deriv φ) 0 * s|
              = |(deriv φ s / s - deriv (deriv φ) 0) * s| := by rw [sub_mul, div_mul_cancel₀ _ hs0]
            _ = |deriv φ s / s - deriv (deriv φ) 0| * |s| := abs_mul _ _
            _ = |deriv φ s / s - deriv (deriv φ) 0| * s := by rw [abs_of_pos hsp]
            _ ≤ ε * s := mul_le_mul_of_nonneg_right h1.le hsp.le
      have hg'_c : ContinuousOn (fun s => deriv φ s - deriv (deriv φ) 0 * s) (Icc 0 t) := fun s hs => by
        have hsd : dist s 0 < δ' := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
          linarith [hs.2, lt_of_lt_of_le htd (min_le_right _ _)]
        exact ((((hδ'b hsd).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
          contDiffAt_const).continuousAt.sub (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
      have hftc : g t - g 0 = ∫ s in (0 : ℝ)..t, (deriv φ s - deriv (deriv φ) 0 * s) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => by
          rw [uIcc_of_le ht.le] at hs; exact hg_d s hs) (hg'_c.intervalIntegrable_of_Icc ht.le)).symm
      have hg0 : g 0 = 0 := by simp [g, hφ0]
      rw [hg0, sub_zero] at hftc
      have hbd : |g t| ≤ ε * (t ^ 2 / 2) := by
        rw [hftc]
        have hi := (intervalIntegral.norm_integral_le_integral_norm ht.le).trans
          (intervalIntegral.integral_mono_on ht.le
            (hg'_c.norm.intervalIntegrable_of_Icc ht.le)
            ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 t)
            fun s hs => by rw [Real.norm_eq_abs]; exact hg_bd s hs)
        have hval : ∫ s in (0 : ℝ)..t, ε * s = ε * (t ^ 2 / 2) := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring
        change |∫ s in (0 : ℝ)..t, (deriv φ s - deriv (deriv φ) 0 * s)| ≤ ∫ s in (0 : ℝ)..t, ε * s at hi
        linarith
      rw [Real.dist_eq, show φ t / t ^ 2 - deriv (deriv φ) 0 / 2 = g t / t ^ 2 by
        dsimp only [g]; field_simp [ht.ne'], abs_div, abs_of_pos (sq_pos_of_ne_zero ht.ne')]
      have := div_le_div_of_nonneg_right hbd (sq_nonneg t)
      have hcan : ε * (t ^ 2 / 2) / t ^ 2 = ε / 2 := by field_simp [ht.ne']
      linarith
    have h0_lim : Tendsto (fun t : ℝ => φ t / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ => C * |t|) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr), self_mem_nhdsWithin] with t ht (htp : 0 < t)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        have hb := (hball (show dist (t, (0 : ℝ), (0 : ℝ)) 0 < r₀ by
          rw [dist_zero_right]; change max |t| (max |(0 : ℝ)| |(0 : ℝ)|) < r₀
          simp only [abs_zero, max_self]
          exact max_lt (by dsimp only [r] at ht; linarith) hr₀)).2 le_rfl
        simp only [mul_zero, abs_zero, zero_pow two_ne_zero, add_zero, zero_add] at hb
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_ne_zero htp.ne')]
        have : |t| ^ 2 = t ^ 2 := sq_abs t
        calc |φ t| / t ^ 2 ≤ (C * |t| ^ 3) / |t| ^ 2 := by rw [this]; exact div_le_div_of_nonneg_right hb (sq_nonneg t)
          _ = C * |t| := by have : |t| ≠ 0 := abs_ne_zero.mpr htp.ne'; field_simp [this]
      · have hc : Continuous (fun t : ℝ => C * |t|) := continuous_const.mul continuous_abs
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have := tendsto_nhds_unique hlim h0_lim
    exact hne (by linarith)
  -- Compact box `C²` bound on `d1H z := fderiv ℝ p.H z (1, 0, 0)`:
  let d1H : Reaction := fun z => fderiv ℝ p.H z (1, 0, 0)
  let K : Set (ℝ × ℝ × ℝ) := Icc (-r) r ×ˢ (Icc (-r) r ×ˢ {(0 : ℝ)})
  have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hK_reg : ∀ z ∈ K, regular p z := fun z hz => hreg z (by
    change max |z.1| (max |z.2.1| |z.2.2|) ≤ 2 * r
    rw [hz.2.2, abs_zero]
    exact max_le ((abs_le.mpr hz.1).trans (by linarith)) (max_le ((abs_le.mpr hz.2.1).trans (by linarith)) (by linarith)))
  have hd1H_cd : ∀ z ∈ K, ContDiffAt ℝ 2 d1H z := fun z hz =>
    (((hK_reg z hz).1.fderiv_right (by simp : (2 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const)
  have hK_ne : K.Nonempty := ⟨(0, 0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨z₁, _, hz₁⟩ := hK_cpt.exists_isMaxOn hK_ne
    (show ContinuousOn (fun z => ‖fderiv ℝ d1H z‖) K from fun z hz =>
      ((hd1H_cd z hz).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt.norm.continuousWithinAt)
  obtain ⟨z₂, _, hz₂⟩ := hK_cpt.exists_isMaxOn hK_ne
    (show ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ d1H) z‖) K from fun z hz =>
      (((hd1H_cd z hz).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_right
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.norm.continuousWithinAt)
  set M₁ := ‖fderiv ℝ d1H z₁‖
  set M₂ := ‖fderiv ℝ (fderiv ℝ d1H) z₂‖
  refine ⟨r, hr, max M₁ M₂ + 1, by positivity, fun a b ha hb => ?_⟩
  have hmem_ab : ∀ t ∈ Icc (0 : ℝ) 1, (a, t * b, (0 : ℝ)) ∈ K := fun t ht =>
    ⟨abs_le.mp ha, abs_le.mp (by rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.2, abs_nonneg b]), rfl⟩
  have h1 : |d1H (a, b, 0) - d1H (a, 0, 0)| ≤ M₁ * |b| := by
    have hm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => d1H (a, t * b, 0))
      (f' := fun t : ℝ => fderiv ℝ d1H (a, t * b, 0) (0, b, 0))
      (fun t ht => by
        have hd := ((hd1H_cd _ (hmem_ab t ht)).differentiableAt (by norm_num)).hasFDerivAt
        have hl : HasDerivAt (fun s : ℝ => (a, s * b, (0 : ℝ))) ((0 : ℝ), b, (0 : ℝ)) t :=
          (hasDerivAt_const t a).prodMk ((((hasDerivAt_id t).mul_const b).congr_deriv (one_mul b)).prodMk (hasDerivAt_const t 0))
        exact (hd.comp_hasDerivAt t hl).hasDerivWithinAt)
      (fun t ht => by
        calc ‖fderiv ℝ d1H (a, t * b, 0) (0, b, 0)‖
            ≤ ‖fderiv ℝ d1H (a, t * b, 0)‖ * ‖((0 : ℝ), b, (0 : ℝ))‖ := (fderiv ℝ d1H _).le_opNorm _
          _ ≤ M₁ * |b| := by
              have hn : ‖((0 : ℝ), b, (0 : ℝ))‖ = |b| := by
                change max |(0 : ℝ)| (max |b| |(0 : ℝ)|) = |b|; simp
              rw [hn]; exact mul_le_mul_of_nonneg_right (hz₁ (hmem_ab t ht)) (abs_nonneg b))
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [Real.norm_eq_abs] using hm
  have h2 : |d1H (a, 0, 0)| ≤ M₂ * a ^ 2 := by
    have hmem_a : ∀ t ∈ Icc (0 : ℝ) 1, (t * a, (0 : ℝ), (0 : ℝ)) ∈ K := fun t ht =>
      ⟨abs_le.mp (by rw [abs_mul, abs_of_nonneg ht.1]; calc t * |a| ≤ 1 * |a| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg a)
                   _ = |a| := one_mul _
                   _ ≤ r := ha),
       ⟨by linarith, by linarith⟩, rfl⟩
    have hda_lip : ∀ t ∈ Icc (0 : ℝ) 1, |fderiv ℝ d1H (t * a, 0, 0) (1, 0, 0)| ≤ M₂ * |a| := fun t ht => by
      have hm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ => fderiv ℝ d1H (s * (t * a), 0, 0) (1, 0, 0))
        (f' := fun s : ℝ => fderiv ℝ (fun z => fderiv ℝ d1H z (1, 0, 0)) (s * (t * a), 0, 0) (t * a, 0, 0))
        (fun s hs => by
          have hmK : (s * (t * a), (0 : ℝ), (0 : ℝ)) ∈ K :=
            ⟨abs_le.mp (by rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg ht.1]
                           calc s * (t * |a|) ≤ 1 * (1 * |a|) := mul_le_mul hs.2 (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg a)) (mul_nonneg ht.1 (abs_nonneg a)) zero_le_one
                           _ = |a| := by ring
                           _ ≤ r := ha), ⟨by linarith, by linarith⟩, rfl⟩
          have hcd1 : ContDiffAt ℝ 1 (fun z => fderiv ℝ d1H z (1, 0, 0)) (s * (t * a), 0, 0) :=
            ((hd1H_cd _ hmK).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
          have hl : HasDerivAt (fun u : ℝ => (u * (t * a), (0 : ℝ), (0 : ℝ))) (t * a, (0 : ℝ), (0 : ℝ)) s :=
            (((hasDerivAt_id s).mul_const (t * a)).congr_deriv (one_mul _)).prodMk
              ((hasDerivAt_const s 0).prodMk (hasDerivAt_const s 0))
          exact ((hcd1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hl).hasDerivWithinAt)
        (fun s hs => by
          have hmK : (s * (t * a), (0 : ℝ), (0 : ℝ)) ∈ K :=
            ⟨abs_le.mp (by rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg ht.1]
                           calc s * (t * |a|) ≤ 1 * (1 * |a|) := mul_le_mul hs.2 (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg a)) (mul_nonneg ht.1 (abs_nonneg a)) zero_le_one
                           _ = |a| := by ring
                           _ ≤ r := ha), ⟨by linarith, by linarith⟩, rfl⟩
          have hfeq : fderiv ℝ (fun z => fderiv ℝ d1H z (1, 0, 0)) (s * (t * a), 0, 0) (t * a, 0, 0) =
              fderiv ℝ (fderiv ℝ d1H) (s * (t * a), 0, 0) (t * a, 0, 0) (1, 0, 0) := by
            have hd2 := ((hd1H_cd _ hmK).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
            have hc := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ), (0 : ℝ))).hasFDerivAt.comp _ hd2.hasFDerivAt).fderiv
            exact congrArg (fun T => T (t * a, 0, 0)) hc
          rw [hfeq]
          calc ‖fderiv ℝ (fderiv ℝ d1H) (s * (t * a), 0, 0) (t * a, 0, 0) (1, 0, 0)‖
              ≤ ‖fderiv ℝ (fderiv ℝ d1H) (s * (t * a), 0, 0)‖ * ‖(t * a, (0 : ℝ), (0 : ℝ))‖ * ‖((1 : ℝ), (0 : ℝ), (0 : ℝ))‖ :=
                ((fderiv ℝ (fderiv ℝ d1H) _ _).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ d1H) _).le_opNorm _) (norm_nonneg _))
            _ ≤ M₂ * |a| := by
                have hn1 : ‖((1 : ℝ), (0 : ℝ), (0 : ℝ))‖ = 1 := by change max |(1 : ℝ)| (max 0 0) = 1; simp
                have hnt : ‖(t * a, (0 : ℝ), (0 : ℝ))‖ ≤ |a| := by
                  change max |t * a| (max |(0 : ℝ)| |(0 : ℝ)|) ≤ |a|
                  simp only [abs_zero, max_self, abs_mul, abs_of_nonneg ht.1]
                  exact max_le ((mul_le_mul_of_nonneg_right ht.2 (abs_nonneg a)).trans_eq (one_mul _)) (abs_nonneg a)
                rw [hn1, mul_one]
                exact mul_le_mul (hz₂ hmK) hnt (norm_nonneg _) (norm_nonneg (fderiv ℝ (fderiv ℝ d1H) z₂)))
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      simpa [Real.norm_eq_abs, show fderiv ℝ d1H (0, 0, 0) (1, 0, 0) = 0 from hHuu0] using hm
    have hm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => d1H (t * a, 0, 0))
      (f' := fun t : ℝ => a * fderiv ℝ d1H (t * a, 0, 0) (1, 0, 0))
      (fun t ht => by
        have hd := ((hd1H_cd _ (hmem_a t ht)).differentiableAt (by norm_num)).hasFDerivAt
        have hl : HasDerivAt (fun s : ℝ => (s * a, (0 : ℝ), (0 : ℝ))) (a • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) t := by
          have h1 : HasDerivAt (fun s : ℝ => (s * a, (0 : ℝ), (0 : ℝ))) (a, (0 : ℝ), (0 : ℝ)) t :=
            (((hasDerivAt_id t).mul_const a).congr_deriv (one_mul a)).prodMk
              ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_const t (0 : ℝ)))
          have heq_v : (a, (0 : ℝ), (0 : ℝ)) = a • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
            simp [Prod.smul_mk]
          rwa [heq_v] at h1
        have hcomp : HasDerivAt (fun s : ℝ => d1H (s * a, 0, 0)) (a * fderiv ℝ d1H (t * a, 0, 0) (1, 0, 0)) t :=
          (HasFDerivAt.comp_hasDerivAt (l := d1H) t hd hl).congr_deriv (by rw [map_smul, smul_eq_mul])
        exact hcomp.hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |a| * |fderiv ℝ d1H (t * a, 0, 0) (1, 0, 0)|
            ≤ |a| * (M₂ * |a|) := mul_le_mul_of_nonneg_left (hda_lip t ht) (abs_nonneg a)
          _ = M₂ * a ^ 2 := by rw [← sq_abs a]; ring)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [Real.norm_eq_abs, show d1H (0, 0, 0) = 0 from hHu0] using hm
  have htri : |d1H (a, b, 0)| ≤ |d1H (a, b, 0) - d1H (a, 0, 0)| + |d1H (a, 0, 0)| := by
    have := abs_add_le (d1H (a, b, 0) - d1H (a, 0, 0)) (d1H (a, 0, 0)); simpa using this
  nlinarith [le_max_left M₁ M₂, le_max_right M₁ M₂, abs_nonneg b, sq_nonneg a]

private lemma contDiffAt_F_u {p : Model} (hL : 0 < p.L) (n : ℕ) {u v : X} (hs : safe p 0 u v) :
    ContDiffAt ℝ ∞ (fun u' : X => F p n 0 u' v) u := by
  have hl : ContDiffAt ℝ ∞ (fun u' : X => ((0 : ℝ), u', v)) u :=
    (contDiffAt_const (c := (0 : ℝ))).prodMk (contDiffAt_id.prodMk (contDiffAt_const (c := v)))
  exact ContDiffAt.comp (g := fun q : ℝ × X × X => F p n q.1 q.2.1 q.2.2) (f := fun u' : X => ((0 : ℝ), u', v))
    u (contDiffAt_F hL n hs) hl

/-- Constant-shift expansion remainder for `F p n e (U + w) v - F p n 0 U v - m • w`
with exact unit coefficient on `|2 * avg U - m| * ‖w‖`. -/
theorem F_diff_shift_bound {p : Model} (ip : IncomingParams p) (ha : admissible p) :
    ∃ r_F > (0 : ℝ), r_F ≤ ip.R_inc / 2 ∧ ∃ C_quad > (0 : ℝ),
      ∀ (n : ℕ) (e : ℝ) (U w v : X) (m : ℝ),
        e ∈ Icc 0 ip.e_safe → proj n U = U → proj n w = w →
        ‖U‖ < r_F → ‖U + w‖ < r_F → ‖v‖ < r_F →
        ‖F p n e (U + w) v - F p n 0 U v - m • w‖ ≤
          ip.C_Fe * e + |2 * avg U - m| * ‖w‖ +
          C_quad * (‖w‖ ^ 2 + (‖Q U‖ + ‖Q v‖ + (avg U) ^ 2 + |avg v|) * ‖w‖) := by
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  have h0e : (0 : ℝ) ∈ Icc 0 ip.e_safe := ⟨le_rfl, ip.he_safe_pos.le⟩
  have h0n : ‖(0 : X)‖ < ip.R_inc := by simpa using ip.hR_inc_pos
  have hs0 : safe p 0 0 0 := ip.hsafe_ball 0 h0e 0 0 h0n h0n
  obtain ⟨r_H, hr_H, C_H, hC_H, hHu_bd⟩ := H_u_quad_bound ha
  -- Smooth coefficient map `d1F_map (u, v) = bundle (pointwise p f_u 0 u v)`:
  let d1F_map : X × X → X := fun q =>
    fderiv ℝ (fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2) (0, q.1, q.2) (0, flat 1, 0)
  have hd1F_cd : ContDiffAt ℝ 1 d1F_map (0, 0) := by
    have hF_cd : ContDiffAt ℝ ∞ (fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2) (0, 0, 0) :=
      contDiffAt_F hL 0 hs0
    have hfd_cd : ContDiffAt ℝ 1
        (fun z : ℝ × X × X => fderiv ℝ (fun z' : ℝ × X × X => F p 0 z'.1 z'.2.1 z'.2.2) z) (0, 0, 0) :=
      hF_cd.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)
    have happ : ContDiffAt ℝ 1
        (fun z : ℝ × X × X => fderiv ℝ (fun z' : ℝ × X × X => F p 0 z'.1 z'.2.1 z'.2.2) z (0, flat 1, 0))
        (0, 0, 0) :=
      hfd_cd.clm_apply contDiffAt_const
    exact happ.comp (0, 0) (contDiffAt_const.prodMk contDiffAt_id)
  have hlip_ex : ∃ K_d1 : ℝ≥0, ∃ r_d1 > (0 : ℝ),
      LipschitzOnWith K_d1 d1F_map (Metric.ball ((0 : X), (0 : X)) r_d1) := by
    have hcd_ev : ∀ᶠ q in 𝓝 ((0 : X), (0 : X)), ContDiffAt ℝ 1 d1F_map q :=
      hd1F_cd.eventually (by simp)
    have hfd_c : ContinuousAt (fun q => ‖fderiv ℝ d1F_map q‖) (0, 0) :=
      (hd1F_cd.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.norm
    have hbd_ev : ∀ᶠ q in 𝓝 ((0 : X), (0 : X)), ‖fderiv ℝ d1F_map q‖ ≤ ‖fderiv ℝ d1F_map (0, 0)‖ + 1 :=
      hfd_c.eventually (ge_mem_nhds (by linarith))
    obtain ⟨r_d1, hr_d1, hr_b⟩ := Metric.eventually_nhds_iff.mp (hcd_ev.and hbd_ev)
    let K_d1 : ℝ≥0 := ⟨‖fderiv ℝ d1F_map (0, 0)‖ + 1, by positivity⟩
    refine ⟨K_d1, r_d1, hr_d1, (convex_ball _ _).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun q hq => (hr_b hq).1.differentiableAt (by norm_num))
      (fun q hq => by exact_mod_cast (hr_b hq).2)⟩
  obtain ⟨K_d1, r_d1, hr_d1, hK_lip⟩ := hlip_ex
  have hr_d1_sub : Metric.ball ((0 : X), (0 : X)) r_d1 ⊆ Metric.ball ((0 : X), (0 : X)) r_d1 := Subset.rfl
  let U_d1 : Set (X × X) := Metric.ball ((0 : X), (0 : X)) r_d1
  set r_F := min (ip.R_inc / 2) (min r_d1 r_H)
  have hr_F_pos : 0 < r_F := lt_min (half_pos ip.hR_inc_pos) (lt_min hr_d1 hr_H)
  have hr_F_half : r_F ≤ ip.R_inc / 2 := min_le_left _ _
  have hr_F_d1 : r_F ≤ r_d1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_F_H : r_F ≤ r_H := (min_le_right _ _).trans (min_le_right _ _)
  have hd1F_eq : ∀ u v : X, safe p 0 u v →
      d1F_map (u, v) = bundle (pointwise p (fun z => fderiv ℝ p.f z (1, 0, 0)) 0 u v) := fun u v hs => by
    have hd_full := ((contDiffAt_F hL 0 hs).differentiableAt (by simp)).hasFDerivAt
    have hL_in : HasFDerivAt (fun u' : X => ((0 : ℝ), u', v))
        ((0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] X))) u :=
      (hasFDerivAt_const (0 : ℝ) u).prodMk ((hasFDerivAt_id u).prodMk (hasFDerivAt_const v u))
    have hcomp := HasFDerivAt.comp u hd_full hL_in
    have heq_f : fderiv ℝ (fun u' : X => F p 0 0 u' v) u (flat 1) = d1F_map (u, v) := by
      have hf := hcomp.fderiv
      change fderiv ℝ ((fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2) ∘ fun u' : X => ((0 : ℝ), u', v)) u = _ at hf
      change fderiv ℝ ((fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2) ∘ fun u' : X => ((0 : ℝ), u', v)) u (flat 1) = _
      rw [hf]; rfl
    rw [← heq_f, fderiv_F_u_eq_mulX hL 0 hs, mulX_comm, mulX_flat p hL, one_smul]
    ext j; simp [proj_apply]
  have hf_u_diff_le : ∀ n : ℕ, ∀ u₁ v₁ u₂ v₂ w : X,
      ‖u₁‖ < r_F → ‖v₁‖ < r_F → ‖u₂‖ < r_F → ‖v₂‖ < r_F →
      ‖fderiv ℝ (fun u' => F p n 0 u' v₁) u₁ w - fderiv ℝ (fun u' => F p n 0 u' v₂) u₂ w‖ ≤
        ‖mulXCLM p hL‖ * (K_d1 : ℝ) * max ‖u₁ - u₂‖ ‖v₁ - v₂‖ * ‖w‖ :=
    fun n u₁ v₁ u₂ v₂ w hu₁ hv₁ hu₂ hv₂ => by
      have hs1 := ip.hsafe_ball 0 h0e u₁ v₁ (by linarith) (by linarith)
      have hs2 := ip.hsafe_ball 0 h0e u₂ v₂ (by linarith) (by linarith)
      rw [fderiv_F_u_eq_mulX hL n hs1, fderiv_F_u_eq_mulX hL n hs2,
        ← hd1F_eq u₁ v₁ hs1, ← hd1F_eq u₂ v₂ hs2,
        ← projCLM_eq_proj, ← projCLM_eq_proj n (mulX p (d1F_map (u₂, v₂)) w), ← map_sub, projCLM_eq_proj,
        ← mulXCLM_apply p hL, ← mulXCLM_apply p hL, ← sub_apply, ← map_sub]
      refine (norm_proj_le n _).trans ?_
      have hm1 : (u₁, v₁) ∈ U_d1 := hr_d1_sub (by
        rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
        exact max_lt (lt_of_lt_of_le hu₁ hr_F_d1) (lt_of_lt_of_le hv₁ hr_F_d1))
      have hm2 : (u₂, v₂) ∈ U_d1 := hr_d1_sub (by
        rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
        exact max_lt (lt_of_lt_of_le hu₂ hr_F_d1) (lt_of_lt_of_le hv₂ hr_F_d1))
      have hl := hK_lip.dist_le_mul (u₁, v₁) hm1 (u₂, v₂) hm2
      rw [dist_eq_norm, dist_eq_norm, Prod.norm_def] at hl
      calc ‖mulXCLM p hL (d1F_map (u₁, v₁) - d1F_map (u₂, v₂)) w‖
          ≤ ‖mulXCLM p hL‖ * ‖d1F_map (u₁, v₁) - d1F_map (u₂, v₂)‖ * ‖w‖ :=
            ((mulXCLM p hL _).le_opNorm w).trans
              (mul_le_mul_of_nonneg_right ((mulXCLM p hL).le_opNorm _) (norm_nonneg w))
        _ ≤ ‖mulXCLM p hL‖ * ((K_d1 : ℝ) * max ‖u₁ - u₂‖ ‖v₁ - v₂‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (norm_nonneg (mulXCLM p hL))) (norm_nonneg w)
        _ = ‖mulXCLM p hL‖ * (K_d1 : ℝ) * max ‖u₁ - u₂‖ ‖v₁ - v₂‖ * ‖w‖ := by ring
  set C_m := ‖mulXCLM p hL‖ * (K_d1 : ℝ)
  set C_quad := max C_m C_H + 1
  refine ⟨r_F, hr_F_pos, hr_F_half, C_quad, by positivity, fun n e U w v m he _hUp hwp hU hUw hv => ?_⟩
  have hU_inc : ‖U‖ < ip.R_inc := by linarith
  have hUw_inc : ‖U + w‖ < ip.R_inc := by linarith
  have hv_inc : ‖v‖ < ip.R_inc := by linarith
  -- Piece 1: `F^e(U+w, v) - F^0(U+w, v)`
  have hp1 : ‖F p n e (U + w) v - F p n 0 (U + w) v‖ ≤ ip.C_Fe * e :=
    ip.hF_e_lip n e he (U + w) v hUw_inc hv_inc
  -- Piece 2: Taylor remainder `F^0(U+w, v) - F^0(U, v) - D_u F^0(U, v) w`
  have hp2 : ‖F p n 0 (U + w) v - F p n 0 U v - fderiv ℝ (fun u' => F p n 0 u' v) U w‖ ≤ C_m * ‖w‖ ^ 2 := by
    let φ : ℝ → X := fun t => F p n 0 (U + t • w) v - t • fderiv ℝ (fun u' => F p n 0 u' v) U w
    have hmem_t : ∀ t ∈ Icc (0 : ℝ) 1, ‖U + t • w‖ < r_F := fun t ht => by
      have heq : U + t • w = (1 - t) • U + t • (U + w) := by module
      rw [heq]
      calc ‖(1 - t) • U + t • (U + w)‖
          ≤ (1 - t) * ‖U‖ + t * ‖U + w‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1])
        _ < (1 - t) * r_F + t * r_F := by
            by_cases ht0 : t = 0
            · subst ht0; simpa using hU
            · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              have h1 := mul_le_mul_of_nonneg_left hU.le (by linarith [ht.2] : 0 ≤ 1 - t)
              have h2 := mul_lt_mul_of_pos_left hUw htp
              linarith
        _ = r_F := by ring
    have hm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ)
      (f' := fun t => fderiv ℝ (fun u' => F p n 0 u' v) (U + t • w) w - fderiv ℝ (fun u' => F p n 0 u' v) U w)
      (fun t ht => by
        have hst := ip.hsafe_ball 0 h0e (U + t • w) v (by linarith [hmem_t t ht]) hv_inc
        have hcd_u : ContDiffAt ℝ ∞ (fun u' : X => F p n 0 u' v) (U + t • w) :=
          contDiffAt_F_u hL n hst
        have hd_u : HasFDerivAt (fun u' : X => F p n 0 u' v)
            (fderiv ℝ (fun u' => F p n 0 u' v) (U + t • w)) (U + t • w) :=
          (hcd_u.differentiableAt (by simp)).hasFDerivAt
        have hl : HasDerivAt (fun s : ℝ => U + s • w) w t := by
          simpa using ((hasDerivAt_id t).smul_const w).const_add U
        have hlin : HasDerivAt (fun s : ℝ => s • fderiv ℝ (fun u' => F p n 0 u' v) U w)
            (fderiv ℝ (fun u' => F p n 0 u' v) U w) t := by
          simpa using (hasDerivAt_id t).smul_const (fderiv ℝ (fun u' => F p n 0 u' v) U w)
        exact ((HasFDerivAt.comp_hasDerivAt (l := fun u' : X => F p n 0 u' v) t hd_u hl).sub hlin).hasDerivWithinAt)
      (fun t ht => by
        have hd := hf_u_diff_le n (U + t • w) v U v w (hmem_t t ht) hv hU hv
        rw [show U + t • w - U = t • w by abel, sub_self, norm_zero,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, max_eq_left (mul_nonneg ht.1 (norm_nonneg w))] at hd
        calc _ ≤ C_m * (t * ‖w‖) * ‖w‖ := hd
          _ ≤ C_m * (1 * ‖w‖) * ‖w‖ := by
              have hCm_nn : 0 ≤ C_m := by positivity
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)) hCm_nn)
                (norm_nonneg w)
          _ = C_m * ‖w‖ ^ 2 := by ring)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hre : F p n 0 (U + w) v - F p n 0 U v - fderiv ℝ (fun u' => F p n 0 u' v) U w =
        F p n 0 (U + w) v - fderiv ℝ (fun u' => F p n 0 u' v) U w - F p n 0 U v := by abel
    rw [hre]; simpa [φ] using hm
  -- Piece 3: `(D_u F^0(U, v) - D_u F^0(flat (avg U), flat (avg v))) w`
  have hflU_lt : ‖flat (avg U)‖ < r_F := by
    rw [Spectral.norm_flat]; exact lt_of_le_of_lt (lp.norm_apply_le_norm (by simp) U 0) hU
  have hflv_lt : ‖flat (avg v)‖ < r_F := by
    rw [Spectral.norm_flat]; exact lt_of_le_of_lt (lp.norm_apply_le_norm (by simp) v 0) hv
  have hp3 : ‖fderiv ℝ (fun u' => F p n 0 u' v) U w -
      fderiv ℝ (fun u' => F p n 0 u' (flat (avg v))) (flat (avg U)) w‖ ≤
      C_m * (‖Q U‖ + ‖Q v‖) * ‖w‖ := by
    have hd := hf_u_diff_le n U v (flat (avg U)) (flat (avg v)) w hU hv hflU_lt hflv_lt
    have h1 : U - flat (avg U) = Q U := rfl
    have h2 : v - flat (avg v) = Q v := rfl
    rw [h1, h2] at hd
    exact hd.trans (by
      have hm : max ‖Q U‖ ‖Q v‖ ≤ ‖Q U‖ + ‖Q v‖ := max_le (by linarith [norm_nonneg (Q v)]) (by linarith [norm_nonneg (Q U)])
      have hCm_nn : 0 ≤ C_m := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hCm_nn) (norm_nonneg w))
  -- Piece 4: `(D_u F^0(flat (avg U), flat (avg v)) w - m • w)`
  have hp4 : ‖fderiv ℝ (fun u' => F p n 0 u' (flat (avg v))) (flat (avg U)) w - m • w‖ ≤
      |2 * avg U - m| * ‖w‖ + C_H * ((avg U) ^ 2 + |avg v|) * ‖w‖ := by
    have hs_fl := ip.hsafe_ball 0 h0e (flat (avg U)) (flat (avg v)) (by linarith) (by linarith)
    rw [fderiv_F_u_flat hL n hs_fl hwp, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hfu_eq : fderiv ℝ p.f (avg U, avg v, 0) (1, 0, 0) =
        2 * avg U + fderiv ℝ p.H (avg U, avg v, 0) (1, 0, 0) := by
      have hreg : regular p (avg U, avg v, 0) := by
        have h0 := hs_fl.1 0 (by simp; linarith)
        simpa [Spectral.value_flat] using h0
      have hlineU : HasDerivAt (fun t : ℝ => (t, avg v, (0 : ℝ))) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) (avg U) :=
        (hasDerivAt_id (avg U)).prodMk ((hasDerivAt_const (avg U) (avg v)).prodMk (hasDerivAt_const (avg U) (0 : ℝ)))
      have hd_f : HasDerivAt (fun t : ℝ => p.f (t, avg v, 0)) (fderiv ℝ p.f (avg U, avg v, 0) (1, 0, 0)) (avg U) :=
        HasFDerivAt.comp_hasDerivAt (l := p.f) (avg U)
          ((contDiffAt_f_reaction hreg.1).differentiableAt (by simp)).hasFDerivAt hlineU
      have hd_H : HasDerivAt (fun t : ℝ => p.H (t, avg v, 0)) (fderiv ℝ p.H (avg U, avg v, 0) (1, 0, 0)) (avg U) :=
        HasFDerivAt.comp_hasDerivAt (l := p.H) (avg U)
          (hreg.1.differentiableAt (by simp)).hasFDerivAt hlineU
      have hd_rhs : HasDerivAt (fun t : ℝ => t ^ 2 - avg v + p.H (t, avg v, 0))
          (2 * avg U + fderiv ℝ p.H (avg U, avg v, 0) (1, 0, 0)) (avg U) := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - avg v) (2 * avg U) (avg U) := by
          simpa using ((hasDerivAt_id (avg U)).pow 2).sub_const (avg v)
        exact h1.fun_add hd_H
      exact hd_f.unique hd_rhs
    rw [hfu_eq]
    have haU_le : |avg U| ≤ r_H := le_trans (lp.norm_apply_le_norm (by simp) U 0) (hU.le.trans hr_F_H)
    have hav_le : |avg v| ≤ r_H := le_trans (lp.norm_apply_le_norm (by simp) v 0) (hv.le.trans hr_F_H)
    have hH := hHu_bd (avg U) (avg v) haU_le hav_le
    have htri : |2 * avg U + fderiv ℝ p.H (avg U, avg v, 0) (1, 0, 0) - m| ≤
        |2 * avg U - m| + |fderiv ℝ p.H (avg U, avg v, 0) (1, 0, 0)| := by
      have := abs_add_le (2 * avg U - m) (fderiv ℝ p.H (avg U, avg v, 0) (1, 0, 0))
      rwa [show 2 * avg U - m + fderiv ℝ p.H (avg U, avg v, 0) (1, 0, 0) =
        2 * avg U + fderiv ℝ p.H (avg U, avg v, 0) (1, 0, 0) - m by ring] at this
    calc _ ≤ (|2 * avg U - m| + C_H * ((avg U) ^ 2 + |avg v|)) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (htri.trans (add_le_add le_rfl hH)) (norm_nonneg w)
      _ = |2 * avg U - m| * ‖w‖ + C_H * ((avg U) ^ 2 + |avg v|) * ‖w‖ := by ring
  -- Combine 4 pieces:
  have hsplit : F p n e (U + w) v - F p n 0 U v - m • w =
      (F p n e (U + w) v - F p n 0 (U + w) v) +
      (F p n 0 (U + w) v - F p n 0 U v - fderiv ℝ (fun u' => F p n 0 u' v) U w) +
      (fderiv ℝ (fun u' => F p n 0 u' v) U w - fderiv ℝ (fun u' => F p n 0 u' (flat (avg v))) (flat (avg U)) w) +
      (fderiv ℝ (fun u' => F p n 0 u' (flat (avg v))) (flat (avg U)) w - m • w) := by abel
  rw [hsplit]
  have hsum : ‖(F p n e (U + w) v - F p n 0 (U + w) v) +
      (F p n 0 (U + w) v - F p n 0 U v - fderiv ℝ (fun u' => F p n 0 u' v) U w) +
      (fderiv ℝ (fun u' => F p n 0 u' v) U w - fderiv ℝ (fun u' => F p n 0 u' (flat (avg v))) (flat (avg U)) w) +
      (fderiv ℝ (fun u' => F p n 0 u' (flat (avg v))) (flat (avg U)) w - m • w)‖ ≤
      ‖F p n e (U + w) v - F p n 0 (U + w) v‖ +
      ‖F p n 0 (U + w) v - F p n 0 U v - fderiv ℝ (fun u' => F p n 0 u' v) U w‖ +
      ‖fderiv ℝ (fun u' => F p n 0 u' v) U w - fderiv ℝ (fun u' => F p n 0 u' (flat (avg v))) (flat (avg U)) w‖ +
      ‖fderiv ℝ (fun u' => F p n 0 u' (flat (avg v))) (flat (avg U)) w - m • w‖ := by
    calc _ ≤ _ + _ := norm_add_le _ _
      _ ≤ (_ + _) + _ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((_ + _) + _) + _ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
  refine hsum.trans ?_
  have hCm_le : C_m ≤ C_quad := by dsimp only [C_quad]; linarith [le_max_left C_m C_H]
  have hCH_le : C_H ≤ C_quad := by dsimp only [C_quad]; linarith [le_max_right C_m C_H]
  have h2_le : C_m * ‖w‖ ^ 2 ≤ C_quad * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hCm_le (sq_nonneg _)
  have h3_le : C_m * (‖Q U‖ + ‖Q v‖) * ‖w‖ ≤ C_quad * (‖Q U‖ + ‖Q v‖) * ‖w‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCm_le (by positivity)) (norm_nonneg w)
  have h4_le : C_H * ((avg U) ^ 2 + |avg v|) * ‖w‖ ≤ C_quad * ((avg U) ^ 2 + |avg v|) * ‖w‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCH_le (by positivity)) (norm_nonneg w)
  linarith [hp1, hp2, hp3, hp4]

end FoldExit.Incoming
