module

public import Solution.Incoming.LagSlow
public import Solution.Incoming.LagBarrier
public import Solution.Incoming.LogarithmicLimit

public section

/-! # Integrable remainder of the mild first variation

The pole estimate is needed only on a final subinterval. On the initial
compact interval we use continuity, allowing rough initial data.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

variable {p : Model} {n : ℕ} {T s t L M : ℝ} {q I : X} {f P : ℝ → X}

lemma variation_growth (hm : mild p n 1 0 (Ico 0 T) I f P)
    (hs : 0 ≤ s) (ht : t ∈ Ico s T) (hT : T-s ≤ 1) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hb : ∀ x ∈ Ico s T, ‖f x + (T-x)⁻¹ • q‖ ≤ (M + L * ‖P x‖) / Real.sqrt (T-x)) :
    ‖P t‖ ≤ Real.exp (2*L) * (‖P s‖ + (M + ‖q‖)) * (1 + |Real.log (T-t)|) := by
  have ht' : Icc 0 t ⊆ Ico 0 T := fun x hx => ⟨hx.1,hx.2.trans_lt ht.2⟩
  have h := mild_restrict_right zero_le_one hs ht.1 (mild_mono hm ht')
  have hgr := lag_slow_gronwall (u := fun y => ‖P y‖) (T := T) (L := L)
    (A := ‖P s‖) (B := M + ‖q‖) ht.1 one_pos (by rw [one_mul]; exact sub_pos.mpr ht.2)
    (by rwa [one_mul]) (norm_nonneg _) (by positivity) hL h.2.1.norm
  simp only [one_mul,mul_one] at hgr
  apply hgr
  intro y hy
  have hr : ∀ x ∈ Icc s y, 0 < T-x :=
    fun x hx => sub_pos.mpr ((hx.2.trans hy.2).trans_lt ht.2)
  have hc : ContinuousOn (fun x => T-x) (Icc s y) := by fun_prop
  have hk : ContinuousOn (fun x => (M + ‖q‖) * (1 / (T-x)) +
      L * (1 / Real.sqrt (T-x)) * ‖P x‖) (Icc s y) :=
    (continuousOn_const.mul (continuousOn_const.div hc fun x hx => (hr x hx).ne')).add
      ((continuousOn_const.mul (continuousOn_const.div hc.sqrt
        fun x hx => (Real.sqrt_pos.mpr (hr x hx)).ne')).mul
        (h.2.1.norm.mono (Icc_subset_Icc_right hy.2)))
  have heq := (h.2.2 y hy).2.2
  simp only [one_mul] at heq
  conv_lhs => rw [heq]
  refine (norm_add_le _ _).trans (add_le_add (norm_heat_le p (sub_nonneg.mpr hy.1) _) ?_)
  refine intervalIntegral.norm_integral_le_of_norm_le hy.1 (ae_of_all _ ?_)
    (hk.intervalIntegrable_of_Icc hy.1)
  intro x hx
  have hx' := Ioc_subset_Icc_self hx
  have hr0 := hr x hx'
  have hsqrt : T-x ≤ Real.sqrt (T-x) := by
    calc
      _ = Real.sqrt (T-x) * Real.sqrt (T-x) := (Real.mul_self_sqrt hr0.le).symm
      _ ≤ _ := mul_le_of_le_one_left (Real.sqrt_nonneg _)
        (Real.sqrt_le_one.mpr ((sub_le_sub_left hx'.1 _).trans hT))
  have hq := hb x ⟨hx'.1,(hx'.2.trans hy.2).trans_lt ht.2⟩
  calc
    _ ≤ ‖f x‖ := norm_heat_le p (sub_nonneg.mpr hx.2) _
    _ ≤ ‖f x + (T-x)⁻¹ • q‖ + ‖(T-x)⁻¹ • q‖ :=
      by simpa only [add_sub_cancel_right] using norm_sub_le (f x + (T-x)⁻¹ • q) ((T-x)⁻¹ • q)
    _ ≤ (M + L*‖P x‖) / Real.sqrt (T-x) + (T-x)⁻¹ * ‖q‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr0)]
      exact add_le_add hq le_rfl
    _ ≤ _ := by
      rw [add_div]
      refine (add_le_add (add_le_add (div_le_div_of_nonneg_left hM hr0 hsqrt) le_rfl)
        le_rfl).trans_eq ?_
      ring

private lemma log_over_sqrt {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (1 + |Real.log r|) / Real.sqrt r ≤ 4 * r ^ (-(3/4:ℝ)) := by
  have hs := Real.sqrt_pos.mpr hr
  have hd := Real.sqrt_pos.mpr hs
  have h := sqrt_log_bound hs (Real.sqrt_le_one.mpr hr1)
  rw [Real.log_sqrt hr.le,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have h1 : 1 + |Real.log r| ≤ 4 / Real.sqrt (Real.sqrt r) := by
    rw [le_div_iff₀ hd]
    linarith only [h,hd]
  refine (div_le_div_of_nonneg_right h1 hs.le).trans_eq ?_
  rw [div_div,Real.rpow_neg hr.le,← div_eq_mul_inv]
  congr 1
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hr.le,← Real.rpow_add hr]
  norm_num

private lemma variation_dominant {d A : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hA : 0 ≤ A) {x : ℝ}
    (hx : x ≤ A * (1 + |Real.log d|)) :
    (M + L*x) / Real.sqrt d ≤ ((M + L*A)*4) * d ^ (-(3/4:ℝ)) := by
  have hnum : M + L*x ≤ (M + L*A) * (1 + |Real.log d|) := by
    linarith only [mul_le_mul_of_nonneg_left hx hL,mul_nonneg hM (abs_nonneg (Real.log d))]
  refine (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg d)).trans ?_
  rw [mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (log_over_sqrt hd hd1) (by positivity)

theorem variation_regularized (hm : mild p n 1 0 (Ico 0 T) I f P)
    (hf : ContinuousOn f (Ico 0 T)) (hs : s ∈ Ico 0 T) (hT : T-s ≤ 1)
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hb : ∀ x ∈ Ico s T, ‖f x + (T-x)⁻¹ • q‖ ≤ (M + L * ‖P x‖) / Real.sqrt (T-x)) :
    IntegrableOn (fun x => f x + (T-x)⁻¹ • q) (Ioc 0 T) := by
  have hd : ContinuousOn (fun x => T-x) (Ico 0 T) := by fun_prop
  have hc : ContinuousOn (fun x => f x + (T-x)⁻¹ • q) (Ico 0 T) :=
    hf.add ((hd.inv₀
      (fun x hx => (sub_pos.mpr hx.2).ne')).smul continuousOn_const)
  rw [← Ioc_union_Ioc_eq_Ioc hs.1 hs.2.le]
  refine IntegrableOn.union ?_ ?_
  · exact (hc.mono (show Icc 0 s ⊆ Ico 0 T from fun _ hx =>
      ⟨hx.1,hx.2.trans_lt hs.2⟩)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let A := Real.exp (2*L) * (‖P s‖ + (M + ‖q‖))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hpow := (intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := T-s)
    (r := -(3/4:ℝ)) (by norm_num)).comp_sub_left T
  rw [sub_zero,sub_sub_cancel] at hpow
  have hi : IntegrableOn (fun x => (T-x)^(-(3/4:ℝ))) (Ioc s T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).mp hpow.symm
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hc' := hc.mono (show Ioo s T ⊆ Ico 0 T from fun _ hx => ⟨hs.1.trans hx.1.le,hx.2⟩)
  refine ((hi.mono_set Ioo_subset_Ioc_self).const_mul ((M + L*A)*4)).mono'
    (hc'.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' := Ioo_subset_Ico_self ht
  exact (hb t ht').trans (variation_dominant (sub_pos.mpr ht.2)
    ((sub_le_sub_left ht.1.le _).trans hT) hM hL hA
    (variation_growth hm hs.1 ht' hT hM hL hb))

end FoldExit.Incoming
