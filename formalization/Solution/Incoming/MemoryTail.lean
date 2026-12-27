module

public import Solution.Incoming.ScaledDisplacement

public section

/-! # Splitting off the two exponential tails of the memory integral -/

noncomputable section
open Set Filter MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

variable {c M B T t D θ : ℝ} {m k : ℝ → X}

lemma memory_decay (hc : 0 < c) (hT : 0 ≤ T)
    (hm : ∀ s ≥ 0, ‖m s‖ ≤ Real.exp (-c*s)*M) :
    ‖∫ s in Ici T, m s‖ ≤ Real.exp (-c*T)/c*M := by
  rw [integral_Ici_eq_integral_Ioi]
  have hi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) T).mul_const M
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hm s (hT.trans (le_of_lt hs))
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos hc),neg_div_neg_eq]

lemma transient_tail (hc : 0 < c) (hM : 0 ≤ M) (hB : 0 ≤ B) (hT : 0 ≤ T) (ht : T ≤ t)
    (hk : ∀ s ∈ Icc T t, ‖k s‖ ≤ Real.exp (-c*s)*M + B) :
    ‖∫ s in T..t, k s‖ ≤ Real.exp (-c*T)/c*M + t*B := by
  have hi : IntervalIntegrable (fun s => Real.exp (-c*s)*M) volume T t := (show Continuous (fun s : ℝ => Real.exp (-c*s)*M) by fun_prop).intervalIntegrable T t
  refine (intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ ?_)
    (hi.add (intervalIntegrable_const (c := B)))).trans ?_
  · exact fun s hs => hk s ⟨hs.1.le,hs.2⟩
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const,smul_eq_mul,
    ← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) T) ht,
    integral_exp_mul_Ioi (neg_neg_of_pos hc),integral_exp_mul_Ioi (neg_neg_of_pos hc),
    neg_div_neg_eq,neg_div_neg_eq]
  exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hM)
    (mul_le_mul_of_nonneg_right (sub_le_self _ hT) hB)

theorem propagated_memory (p : Model) (hc : 0 < c) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hT : 0 ≤ T) (ht : T ≤ t) (hθ : 0 ≤ θ)
    (hki : IntervalIntegrable k volume 0 t) (hmi : IntegrableOn m (Ici 0))
    (hm : ∀ s ≥ 0, ‖m s‖ ≤ Real.exp (-c*s)*M)
    (hk : ∀ s ∈ Icc T t, ‖k s‖ ≤ Real.exp (-c*s)*M + B)
    (h : ∀ s ∈ Icc 0 T, ‖k s - heat p θ (m s)‖ ≤ D) :
    ‖(∫ s in (0:ℝ)..t, k s) - heat p θ (∫ s in Ici 0, m s)‖ ≤
      T*D + 2*(Real.exp (-c*T)/c*M) + t*B := by
  have hki₁ := hki.mono_set (show uIcc (0:ℝ) T ⊆ uIcc 0 t by
    rw [uIcc_of_le hT,uIcc_of_le (hT.trans ht)]; exact Icc_subset_Icc_right ht)
  have hki₂ := hki.mono_set (show uIcc T t ⊆ uIcc 0 t by
    rw [uIcc_of_le ht,uIcc_of_le (hT.trans ht)]; exact Icc_subset_Icc_left hT)
  have hi : IntervalIntegrable m volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hmi.mono_set fun _ hx => hx.1.le)
  let H := heatCLM p θ hθ
  have hj : IntervalIntegrable (fun s => H (m s)) volume 0 T :=
    ⟨H.integrable_comp hi.1,H.integrable_comp hi.2⟩
  have h₁ : ‖(∫ s in (0:ℝ)..T, k s) - H (∫ s in (0:ℝ)..T, m s)‖ ≤ T*D := by
    rw [← H.intervalIntegral_comp_comm hi,← intervalIntegral.integral_sub hki₁ hj]
    have h' : ∀ s ∈ Ioc 0 T, ‖k s - H (m s)‖ ≤ D := by
      intro s hs
      rw [show H = heatCLM p θ hθ from rfl,heatCLM_eq_heat]
      exact h s ⟨hs.1.le,hs.2⟩
    refine (intervalIntegral.norm_integral_le_of_norm_le hT (ae_of_all _ h')
      intervalIntegrable_const).trans_eq ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  have h₂ := transient_tail hc hM hB hT ht hk
  have h₃ : ‖H (∫ s in Ici T, m s)‖ ≤ Real.exp (-c*T)/c*M := by
    rw [show H = heatCLM p θ hθ from rfl,heatCLM_eq_heat]
    exact (norm_heat_le p hθ _).trans (memory_decay hc hT hm)
  have heq := intervalIntegral.integral_Ici_sub_Ici' hmi (hmi.mono_set (Ici_subset_Ici.mpr hT))
  rw [← intervalIntegral.integral_add_adjacent_intervals hki₁ hki₂,← heatCLM_eq_heat p _ hθ,
    sub_eq_iff_eq_add.mp heq,map_add,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add h₁ ((norm_sub_le _ _).trans
    (add_le_add h₂ h₃))).trans_eq ?_)
  ring

end FoldExit.Incoming
