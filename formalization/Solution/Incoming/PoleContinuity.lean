module

public import Solution.Incoming.EarlyChange

public section

/-! # Quantitative continuity after removal of a simple pole -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {n : ℕ} {s t u T L M B R d : ℝ} {a q : X} {P f : ℝ → X}

lemma variation_split (hst : s ≤ t) (ht : t ≤ u) (hu : u < T)
    (hm : mild p n 1 s (Icc s u) (P s) f P) (q : X) :
    regularized T q P u - regularized T q P t =
      (heat p (u-s) (P s) - heat p (t-s) (P s)) +
      (∫ x in s..t, heat p (u-x) (f x) - heat p (t-x) (f x)) +
      ∫ x in t..u, compensated p T q f u x := by
  obtain ⟨_,hi,he⟩ := hm.2.2 u (right_mem_Icc.mpr (hst.trans ht))
  obtain ⟨_,hj,he'⟩ := hm.2.2 t ⟨hst,ht⟩
  simp only [one_mul] at hi he hj he'
  have hi₁ : IntervalIntegrable (fun x => heat p (u-x) (f x)) volume s t :=
    hi.mono_set (by rw [uIcc_of_le hst,uIcc_of_le (hst.trans ht)]; exact Icc_subset_Icc_right ht)
  have hi₂ : IntervalIntegrable (fun x => heat p (u-x) (f x)) volume t u :=
    hi.mono_set (by rw [uIcc_of_le ht,uIcc_of_le (hst.trans ht)]; exact Icc_subset_Icc_left hst)
  obtain ⟨hk,hk'⟩ := pole_weight ht hu
  have hl : IntervalIntegrable (fun x => (T-x)⁻¹ • q) volume t u :=
    hk.smul_continuousOn continuousOn_const
  unfold regularized compensated
  rw [he,he',← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    intervalIntegral.integral_sub hi₁ hj,intervalIntegral.integral_add hi₂ hl,
    intervalIntegral.integral_smul_const,hk',sub_smul]
  abel

lemma variation_increment (hst : s ≤ t) (ht : t ≤ u) (hu : u < T) (hs : T-s ≤ 1)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hM : ‖P s‖ ≤ M)
    (hm : mild p n 1 s (Icc s u) (P s) f P)
    (hq : ∀ r, 0 ≤ r → ‖heat p r q - q‖ ≤ Real.sqrt r * B)
    (hf : ∀ x ∈ Ico s T, ‖f x + (T-x)⁻¹ • q‖ ≤ L * logWeight (T-x) / Real.sqrt (T-x)) :
    ‖regularized T q P u - regularized T q P t‖ ≤
      (M/(T-s)+(2*L+B)+6*(L+B))*Real.sqrt (T-t)*logWeight (T-t) := by
  have hp := sub_pos.mpr (ht.trans_lt hu)
  have hs' := sub_pos.mpr ((hst.trans ht).trans_lt hu)
  have h₀ : ‖heat p (u-s) (P s)-heat p (t-s) (P s)‖ ≤
      M/(T-s)*Real.sqrt (T-t)*logWeight (T-t) := by
    have hi := heat_change_pair p (sub_nonneg.mpr hst) (sub_le_sub_right ht s)
      (sub_le_sub_right hu.le s) hs' (P s)
    rw [sub_sub_sub_cancel_right] at hi
    have hM' := (norm_nonneg _).trans hM
    have h₁ : T-t ≤ Real.sqrt (T-t) := (Real.mul_self_sqrt hp.le).symm.trans_le
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr
        ((sub_le_sub_left hst _).trans hs)))
    refine hi.trans ((mul_le_mul_of_nonneg_left hM (by positivity)).trans ?_)
    rw [show (T-t)/(T-s)*M = M/(T-s)*(T-t) by ring]
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (logWeight_one _))
  have h₁ := early_change hst ht hu hs hB hL hq
    (fun _ hx => hf _ ⟨hx.1,hx.2.trans_lt (ht.trans_lt hu)⟩)
  have h₂ := compensated_integral ht hu ((sub_le_sub_left hst _).trans hs) hB hL
    (le_refl 0) hq (f := f) (by
      intro x hx
      simpa only [zero_mul,add_zero] using hf x ⟨hst.trans hx.1,hx.2.trans_lt hu⟩)
  rw [variation_split hst ht hu hm q]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₀ h₁)) h₂).trans_eq (by unfold tailBound; ring))

theorem finite_part_rate (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (hs' : T-s ≤ 1)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hM : ‖P s‖ ≤ M)
    (hm : mild p n 1 0 (Ico 0 T) a f P)
    (hq : ∀ r, 0 ≤ r → ‖heat p r q - q‖ ≤ Real.sqrt r * B)
    (hf : ∀ x ∈ Ico s T, ‖f x + (T-x)⁻¹ • q‖ ≤ L * logWeight (T-x) / Real.sqrt (T-x))
    {y : X} (hy : Tendsto (fun r => P (T-r) - Real.log r • q) (𝓝[>] 0) (𝓝 y)) :
    ‖regularized T q P t - y‖ ≤
      (M/(T-s)+(2*L+B)+6*(L+B))*Real.sqrt (T-t)*logWeight (T-t) := by
  rw [norm_sub_rev]
  refine le_of_tendsto (hy.sub_const (regularized T q P t)).norm ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht)] with r hr
  have h := sub_lt_self T hr.1
  have htr : t ≤ T-r := by linarith only [hr.2]
  have hi := variation_increment hst htr h hs' hB hL hM
    (restart hm hs (hst.trans htr) h) hq hf
  unfold regularized at hi
  rw [sub_sub_cancel] at hi
  exact hi

end FoldExit.Incoming
