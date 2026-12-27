module

public import Solution.Incoming.TrackingUtil

public section

/-! # Slow displacement on the incoming interval

The singular kernel ε/√(T−εt) has uniformly bounded mass. Only the source
ε²/(T−εt) contributes a logarithm. All estimates use physical time.
-/

noncomputable section
open Set Filter MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

/-- Compare a slow component in physical time with a mild reference
trajectory in slow time. No differentiation of either path is needed. -/
theorem slow_mild_comparison {p : Model} {n : ℕ} {e s t : ℝ}
    {v w G₁ G₂ : ℝ → X} {g : ℝ → ℝ}
    (he : 0 < e) (hst : s ≤ t)
    (hv : mild p n e s (Icc s t) (v s) (fun x => e • G₁ x) v)
    (hw : mild p n 1 (e*s) (Icc (e*s) (e*t)) (w (e*s)) G₂ w)
    (hg : ContinuousOn g (Icc s t))
    (hsrc : ∀ x ∈ Icc s t, e * ‖G₁ x - G₂ (e*x)‖ ≤ g x) :
    ‖v t - w (e*t)‖ ≤ ‖v s - w (e*s)‖ + ∫ x in s..t, g x := by
  obtain ⟨_, hi, hvi⟩ := hv.2.2 t (right_mem_Icc.mpr hst)
  obtain ⟨_, hj, hwi⟩ := hw.2.2 (e*t) (right_mem_Icc.mpr (mul_le_mul_of_nonneg_left hst he.le))
  let k := fun z => heat p (1 * (e*t - z)) (G₂ z)
  have hk : IntervalIntegrable (fun x => e • k (e*x)) volume s t := by
    have h : IntervalIntegrable k volume (e*s) (e*t) := hj
    have h' := h.comp_mul_left (c := e)
    rw [mul_div_cancel_left₀ _ he.ne', mul_div_cancel_left₀ _ he.ne'] at h'
    exact h'.smul e
  have hchange : (∫ x in s..t, e • k (e*x)) = ∫ z in e*s..e*t, k z := by
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_mul_left k he.ne',
      smul_smul, mul_inv_cancel₀ he.ne', one_smul]
  change w (e*t) = heat p (1 * (e*t - e*s)) (w (e*s)) + ∫ z in e*s..e*t, k z at hwi
  rw [hvi, hwi, ← hchange, one_mul, ← mul_sub, add_sub_add_comm,
    ← intervalIntegral.integral_sub hi hk]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := mul_nonneg he.le (sub_nonneg.mpr hst)
    rw [← heatCLM_eq_heat p _ h, ← heatCLM_eq_heat p _ h, ← map_sub, heatCLM_eq_heat]
    exact norm_heat_le p h _
  refine intervalIntegral.norm_integral_le_of_norm_le hst (Eventually.of_forall ?_)
    (hg.intervalIntegrable_of_Icc hst)
  intro x hx
  have h := mul_nonneg he.le (sub_nonneg.mpr hx.2)
  dsimp only [k]
  rw [one_mul, ← mul_sub, ← heatCLM_eq_heat p _ h, ← heatCLM_eq_heat p _ h,
    map_smul, ← smul_sub, ← map_sub, heatCLM_eq_heat, norm_smul, Real.norm_eq_abs, abs_of_pos he]
  exact (mul_le_mul_of_nonneg_left (norm_heat_le p h _) he.le).trans (hsrc x ⟨hx.1.le, hx.2⟩)

private lemma singular_integrals {s t T e : ℝ} (hst : s ≤ t) (he : 0 < e)
    (ht : 0 < T - e*t) (hs : T - e*s ≤ 1) :
    (∫ x in s..t, e / (T - e*x)) ≤ |Real.log (T - e*t)| ∧
    (∫ x in s..t, e / Real.sqrt (T - e*x)) ≤ 2 := by
  have hp : ∀ x ∈ Icc s t, 0 < T - e*x :=
    fun x hx => ht.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hx.2 he.le) _)
  have hc : ContinuousOn (fun x => T - e*x) (Icc s t) := by fun_prop
  have hd : ∀ x : ℝ, HasDerivAt (fun y => T - e*y) (-e) x := fun x => by
    simpa using (((hasDerivAt_id' x).const_mul e).const_sub T)
  constructor
  · have hi : (∫ x in s..t, e / (T - e*x)) =
        -Real.log (T - e*t) - -Real.log (T - e*s) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -Real.log (T - e*x))
      · intro x hx
        rw [uIcc_of_le hst] at hx
        exact ((hd x).log (hp x hx).ne').neg.congr_deriv (by ring)
      exact (continuousOn_const.div hc fun x hx => (hp x hx).ne').intervalIntegrable_of_Icc hst
    rw [hi]
    linarith only [Real.log_nonpos (hp s (left_mem_Icc.mpr hst)).le hs, neg_le_abs (Real.log (T - e*t))]
  · have hi : (∫ x in s..t, e / Real.sqrt (T - e*x)) =
        -2 * Real.sqrt (T - e*t) - -2 * Real.sqrt (T - e*s) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -2 * Real.sqrt (T - e*x))
      · intro x hx
        rw [uIcc_of_le hst] at hx
        exact (((hd x).sqrt (hp x hx).ne').const_mul (-2)).congr_deriv (by ring)
      exact (continuousOn_const.div hc.sqrt fun x hx =>
        (Real.sqrt_pos.mpr (hp x hx)).ne').intervalIntegrable_of_Icc hst
    rw [hi]
    linarith only [Real.sqrt_nonneg (T - e*t), Real.sqrt_le_one.mpr hs]

/-- Variable-kernel Gronwall with the singular powers from the lag estimate. -/
theorem lag_slow_gronwall {s t e T A B L : ℝ} {u : ℝ → ℝ}
    (hst : s ≤ t) (he : 0 < e) (ht : 0 < T - e*t) (hs : T - e*s ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hu : ContinuousOn u (Icc s t))
    (h : ∀ y ∈ Icc s t, u y ≤ A*e +
      ∫ x in s..y, B*e * (e / (T - e*x)) + L * (e / Real.sqrt (T - e*x)) * u x) :
    u t ≤ Real.exp (2*L) * (A+B) * e * (1 + |Real.log (T - e*t)|) := by
  let k := fun x => L * (e / Real.sqrt (T - e*x))
  let g := fun x => B*e * (e / (T - e*x))
  have hp : ∀ x ∈ Icc s t, 0 < T - e*x :=
    fun x hx => ht.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hx.2 he.le) _)
  have hc : ContinuousOn (fun x => T - e*x) (Icc s t) := by fun_prop
  have hk : ContinuousOn k (Icc s t) :=
    continuousOn_const.mul (continuousOn_const.div hc.sqrt
      fun x hx => (Real.sqrt_pos.mpr (hp x hx)).ne')
  have hg : ContinuousOn g (Icc s t) :=
    continuousOn_const.mul (continuousOn_const.div hc fun x hx => (hp x hx).ne')
  obtain ⟨_, hsqrt⟩ := singular_integrals hst he ht hs
  have hk2 : (∫ x in s..t, k x) ≤ 2 * L := by
    dsimp only [k]; rw [intervalIntegral.integral_const_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hsqrt hL
  let D := (A+B) * e * (1 + |Real.log (T - e*t)|)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hgr := gronwall_var_kernel (g := fun _ => 0) (A := D) hst hu continuousOn_const hk
    (fun x _ => by dsimp only [k]; positivity)
  have hb : ∀ y ∈ Icc s t, u y ≤ D + (∫ _ in s..y, (0 : ℝ)) + ∫ x in s..y, k x * u x := by
    intro y hy
    have hsub := Icc_subset_Icc_right (b := s) hy.2
    have hi : IntervalIntegrable g volume s y := (hg.mono hsub).intervalIntegrable_of_Icc hy.1
    have hj : IntervalIntegrable (fun x => k x * u x) volume s y := ((hk.mul hu).mono hsub).intervalIntegrable_of_Icc hy.1
    refine (h y hy).trans ?_
    rw [intervalIntegral.integral_add hi hj, ← add_assoc, intervalIntegral.integral_zero, add_zero]
    refine add_le_add_left ?_ _
    have hy1 : T - e*y ≤ 1 :=
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hy.1 he.le) T).trans hs
    have hlog_y := (singular_integrals hy.1 he (hp y hy) hs).1
    have hx : |Real.log (T - e*y)| ≤ |Real.log (T - e*t)| := by
      rw [abs_of_nonpos (Real.log_nonpos (hp y hy).le hy1),
        abs_of_nonpos (Real.log_nonpos ht.le ((sub_le_sub_left (mul_le_mul_of_nonneg_left hst he.le) T).trans hs))]
      exact neg_le_neg (Real.log_le_log ht (sub_le_sub_left (mul_le_mul_of_nonneg_left hy.2 he.le) T))
    dsimp only [g, D]
    rw [intervalIntegral.integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left (hlog_y.trans hx) (mul_nonneg hB he.le)
    linarith only [h1, mul_nonneg hB he.le, mul_nonneg (mul_nonneg hA he.le) (abs_nonneg (Real.log (T - e*t)))]
  have hfinal := hgr hb t (right_mem_Icc.mpr hst)
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hfinal
  refine hfinal.trans ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hk2) hD).trans_eq ?_)
  dsimp only [D]; ring


/-- The physical-time Duhamel estimate with only a pointwise difference
of the two slow forcings as input. -/
theorem slow_displacement {p : Model} {n : ℕ} {e s t T A B L : ℝ}
    {v w G₁ G₂ : ℝ → X} {v₀ w₀ : X}
    (he : 0 < e) (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < T - e*t) (hrs : T - e*s ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hv : mild p n e 0 (Icc 0 t) v₀ (fun x => e • G₁ x) v)
    (hw : mild p n 1 0 (Icc 0 T) w₀ G₂ w)
    (hinit : ‖v s - w (e*s)‖ ≤ A*e)
    (hsrc : ∀ x ∈ Icc s t, let r := T - e*x
      ‖G₁ x - G₂ (e*x)‖ ≤ B*e / r + L / Real.sqrt r * ‖v x - w (e*x)‖) :
    ‖v t - w (e*t)‖ ≤ Real.exp (2*L) * (A+B) * e * (1 + |Real.log (T - e*t)|) := by
  have hmem : MapsTo (fun x => e*x) (Icc s t) (Icc 0 T) := fun x hx =>
    ⟨mul_nonneg he.le (hs.trans hx.1), (mul_le_mul_of_nonneg_left hx.2 he.le).trans
      (sub_pos.mp ht).le⟩
  have hu : ContinuousOn (fun x => ‖v x - w (e*x)‖) (Icc s t) :=
    ((hv.2.1.mono (Icc_subset_Icc_left hs)).sub
      (hw.2.1.comp (continuous_const.mul continuous_id).continuousOn hmem)).norm
  apply lag_slow_gronwall hst he ht hrs hA hB hL hu
  intro y hy
  have hp : ∀ x ∈ Icc s y, 0 < T - e*x := fun x hx =>
    ht.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left (hx.2.trans hy.2) he.le) _)
  have hc : ContinuousOn (fun x => T - e*x) (Icc s y) := by fun_prop
  have hvm := mild_restrict_right he.le hs hy.1 (mild_mono hv (Icc_subset_Icc_right hy.2))
  have hwm := mild_restrict_right zero_le_one (mul_nonneg he.le hs) (mul_le_mul_of_nonneg_left hy.1 he.le)
    (mild_mono hw (Icc_subset_Icc_right (hmem hy).2))
  refine le_trans ?_ (add_le_add hinit le_rfl)
  refine slow_mild_comparison he hy.1 hvm hwm ?_ ?_
  · exact (continuousOn_const.mul (continuousOn_const.div hc fun x hx => (hp x hx).ne')).add
      ((continuousOn_const.mul (continuousOn_const.div hc.sqrt
        fun x hx => (Real.sqrt_pos.mpr (hp x hx)).ne')).mul (hu.mono (Icc_subset_Icc_right hy.2)))
  · intro x hx
    exact (mul_le_mul_of_nonneg_left (hsrc x ⟨hx.1, hx.2.trans hy.2⟩) he.le).trans_eq (by ring)

end FoldExit.Incoming
