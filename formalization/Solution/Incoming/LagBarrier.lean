module

public import Solution.Incoming.TrackingSpeed

public section

/-! # A barrier for the incoming mean (Section 4.2)

For each terminal time we use the value of the growing barrier there as
a constant on the preceding interval. The first contact test uses a left
derivative, so it also applies at the last point of a mild trajectory.
-/

noncomputable section
open Set Filter Topology
namespace FoldExit.Incoming

lemma first_level {f : ℝ → ℝ} {s t B : ℝ} (hst : s ≤ t)
    (hf : ContinuousOn f (Icc s t)) (hs : f s < B) (ht : B ≤ f t) :
    ∃ x ∈ Ioc s t, f x = B ∧ ∀ y ∈ Ico s x, f y < B := by
  let S := Icc s t ∩ f ⁻¹' {B}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨z, hz, hzB⟩ := intermediate_value_Icc hst hf (show B ∈ Icc (f s) (f t) from ⟨hs.le, ht⟩)
  obtain ⟨x, ⟨hx, hxB⟩, hxL⟩ := hS.exists_isLeast ⟨z, hz, hzB⟩
  change f x = B at hxB
  refine ⟨x, ⟨hx.1.lt_of_ne (by rintro rfl; exact hs.ne hxB), hx.2⟩, hxB, ?_⟩
  intro y hy
  by_contra! h
  have hyt := hy.2.le.trans hx.2
  obtain ⟨w, hw, hwB⟩ := intermediate_value_Icc hy.1 (hf.mono (Icc_subset_Icc_right hyt))
    (show B ∈ Icc (f s) (f y) from ⟨hs.le, h⟩)
  exact hy.2.not_ge ((hxL (show w ∈ S from ⟨⟨hw.1, hw.2.trans hyt⟩, hwB⟩)).trans hw.2)

private lemma left_deriv_nonneg {f : ℝ → ℝ} {s x d : ℝ} (hs : s < x)
    (hd : HasDerivWithinAt f d (Iic x) x) (hmax : ∀ y ∈ Ico s x, f y ≤ f x) :
    0 ≤ d := by
  have hm : Iic x \ {x} ∈ 𝓝[<] x := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    change y < x at hy
    exact ⟨hy.le, hy.ne⟩
  have ht : Tendsto (slope f x) (𝓝[<] x) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hm))
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hs] with y hy
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax y ⟨hy.1.le, hy.2⟩)) (sub_nonpos.mpr hy.2.le)

/-- The absolute value cannot first attain a level where the restoring
force is strictly greater than the absolute value of the error. -/
theorem abs_barrier {f : ℝ → ℝ} {s t B : ℝ} (hst : s ≤ t)
    (hf : ContinuousOn f (Icc s t)) (hs : |f s| < B)
    (hboundary : ∀ x ∈ Ioc s t, |f x| = B →
      ∃ d a : ℝ, HasDerivWithinAt f d (Iic x) x ∧ |d + a * f x| < a * B) :
    |f t| < B := by
  by_contra! ht
  obtain ⟨x, hx, heq, hprev⟩ := first_level hst hf.abs hs ht
  obtain ⟨d, a, hd, hlt⟩ := hboundary x hx heq
  rcases le_total 0 (f x) with hp | hn
  · rw [abs_of_nonneg hp] at heq
    have h := left_deriv_nonneg hx.1 hd fun y hy =>
      (le_abs_self _).trans ((hprev y hy).le.trans_eq heq.symm)
    rw [heq] at hlt
    linarith only [h, (abs_lt.mp hlt).2]
  · rw [abs_of_nonpos hn] at heq
    have h := left_deriv_nonneg hx.1 hd.neg fun y hy =>
      (neg_le_abs _).trans ((hprev y hy).le.trans_eq heq.symm)
    rw [← heq, mul_neg] at hlt
    linarith only [h, (abs_lt.mp hlt).1]

lemma eta_cube {e : ℝ} (he : 0 < e) : η e ^ 3 = e := by
  rw [η, ← Real.rpow_natCast, ← Real.rpow_mul he.le]
  norm_num

/-- In the overlap region the small factor ε/r^(3/2) is at most 1/M. -/
lemma overlap_scale {e r M : ℝ} (he : 0 < e) (hM : 1 ≤ M) (hr : M * η e ^ 2 ≤ r) :
    0 < r ∧ M * e ≤ r * Real.sqrt r := by
  have hη : 0 < η e := Real.rpow_pos_of_pos he _
  have hη2 : η e ^ 2 ≤ r := (le_mul_of_one_le_left (sq_nonneg _) hM).trans hr
  have hηr := Real.sqrt_le_sqrt hη2
  rw [Real.sqrt_sq hη.le] at hηr
  have hr0 : 0 < r := (sq_pos_of_pos hη).trans_le hη2
  refine ⟨hr0, ?_⟩
  calc M * e = M * η e ^ 2 * η e := by rw [mul_assoc, ← pow_succ, eta_cube he]
       _ ≤ _ := mul_le_mul hr hηr hη.le hr0.le

lemma sqrt_log_bound {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Real.sqrt r * (1 + |Real.log r|) ≤ 2 := by
  have hs := Real.sqrt_pos.mpr hr
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv, Real.log_sqrt hr.le] at h
  have hh := mul_le_mul_of_nonneg_left h hs.le
  rw [mul_sub, mul_inv_cancel₀ hs.ne'] at hh
  rw [abs_of_nonpos (Real.log_nonpos hr.le hr1)]
  linarith only [hh, hs]

lemma overlap_log {e r M : ℝ} (he : 0 < e) (hM : 1 ≤ M)
    (hr : M * η e ^ 2 ≤ r) (hr1 : r ≤ 1) :
    M * (e * (1 + |Real.log r|)) ≤ 2 * r := by
  obtain ⟨hr0, h⟩ := overlap_scale he hM hr
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1 + |Real.log r|)).trans
    (by rw [mul_assoc, mul_comm 2]; exact mul_le_mul_of_nonneg_left (sqrt_log_bound hr0 hr1) hr0.le)

private lemma barrier_gap {e r c K L B : ℝ} (he : 0 < e) (hr : 0 < r)
    (hK : L + 1 < c * K)
    (hsmall : L * K ^ 2 * e ≤ r * Real.sqrt r) (hB : B = K * e / r) :
    L * (B ^ 2 + e / Real.sqrt r) < c * Real.sqrt r * B := by
  have hs := Real.sqrt_pos.mpr hr
  have h1 : L * B ^ 2 ≤ e / Real.sqrt r := by
    rw [hB, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hs]
    calc
      _ = (L * K ^ 2 * e) * (e * Real.sqrt r) := by ring
      _ ≤ r * Real.sqrt r * (e * Real.sqrt r) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = e * r ^ 2 := by
        rw [show r * Real.sqrt r * (e * Real.sqrt r) = e * r * Real.sqrt r ^ 2 by ring, Real.sq_sqrt hr.le]
        ring
  have h2 : c * Real.sqrt r * B = c * K * (e / Real.sqrt r) := by
    rw [hB]
    field_simp
    rw [Real.sq_sqrt hr.le]; ring
  rw [h2, mul_add]
  calc _ ≤ (L + 1) * (e / Real.sqrt r) := by linarith only [h1]
       _ < _ := mul_lt_mul_of_pos_right hK (by positivity)

/-- Step 1 of the lag estimate. The forcing includes the drift of the
attracting root and the nonlinear Taylor error. -/
theorem lag_barrier {ξ : ℝ → ℝ} {s t e T K L c : ℝ}
    (hst : s ≤ t) (he : 0 < e) (hr : 0 < T - e * t) (hc : 0 < c)
    (hL : 0 ≤ L) (hK : L + 1 < c * K)
    (hsmall : L * K ^ 2 * e ≤ (T - e * t) * Real.sqrt (T - e * t))
    (hξ : ContinuousOn ξ (Icc s t)) (hs : |ξ s| < K * e / (T - e * t))
    (hode : ∀ x ∈ Ioc s t, let r := T - e * x
      ∃ d a : ℝ, HasDerivWithinAt ξ d (Iic x) x ∧ c * Real.sqrt r ≤ a ∧
        |d + a * ξ x| ≤ L * (ξ x ^ 2 + e / Real.sqrt r)) :
    |ξ t| < K * e / (T - e * t) := by
  refine abs_barrier hst hξ hs ?_
  intro x hx hB
  obtain ⟨d, a, hd, ha, herr⟩ := hode x hx
  have hrx := Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_left hx.2 he.le) T)
  have hdiv := div_le_div_of_nonneg_left he.le (Real.sqrt_pos.mpr hr) hrx
  have hba := (mul_le_mul_of_nonneg_left hrx hc.le).trans ha
  refine ⟨d, a, hd, herr.trans_lt ?_⟩
  rw [← sq_abs (ξ x)]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv) hL).trans_lt
    ((barrier_gap he hr hK hsmall hB).trans_le
      (by rw [hB]; exact mul_le_mul_of_nonneg_right hba ((abs_nonneg _).trans_eq hB)))

end FoldExit.Incoming
