module

public import Solution.Incoming.EnergyNorm
public import Solution.Incoming.TrackingUtil

public section

/-! # Shifted comparison for an initially vanishing difference -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

variable {p : Model} {n : ℕ} {T t A γ : ℝ} {f y : ℝ → X}

lemma coefficients_mild {d s : ℝ} {S : Set ℝ} {w : X} (hd : 0 ≤ d)
    (hs : ∀ t ∈ S, s ≤ t) (hm : mild p n d s S w f y) :
    mild p n d s S (coefficients p w) (fun t => coefficients p (f t))
      (fun t => coefficients p (y t)) := by
  refine ⟨congrArg (coefficients p) hm.1,(coefficients p).continuous.comp_continuousOn hm.2.1,?_⟩
  intro t ht
  obtain ⟨hp,hi,he⟩ := hm.2.2 t ht
  have hst := hs t ht
  have hmap : IntervalIntegrable
      (fun r => coefficients p (heat p (d*(t-r)) (f r))) volume s t :=
    ⟨(coefficients p).integrable_comp hi.1,(coefficients p).integrable_comp hi.2⟩
  have heq : ∀ x ∈ uIoc s t, coefficients p (heat p (d*(t-x)) (f x)) =
      heat p (d*(t-x)) (coefficients p (f x)) := by
    rw [uIoc_of_le hst]
    exact fun x hx => coefficients_heat p (mul_nonneg hd (sub_nonneg.mpr hx.2)) _
  refine ⟨?_,hmap.congr heq,?_⟩
  · have h : proj n (coefficients p (y t)) = coefficients p (proj n (y t)) := by
      ext j
      simp only [coefficients_apply,coef,proj_apply]
      split <;> simp
    rw [h,hp]
  · dsimp only
    rw [he,map_add,coefficients_heat p (mul_nonneg hd (sub_nonneg.mpr hst)),
      ← (coefficients p).intervalIntegral_comp_comm hi]
    congr 1
    exact intervalIntegral.integral_congr_ae (ae_of_all _ heq)

lemma shifted_zero_bound (hγ : 0 < γ) (hA : 0 ≤ A)
    (hm : mild p n 1 0 (Icc 0 T) 0 f y)
    (hc : ContinuousOn f (Icc 0 T))
    (hb : ∀ x ∈ Icc 0 T, ‖f x - (-γ) • y x‖ ≤ A)
    (ht : t ∈ Icc 0 T) : ‖y t‖ ≤ A / γ := by
  have hu := mild_shift (m := -γ) (ht.1.trans ht.2) hm hc t ht
  have h0 : heat p (t-0) 0 = 0 := by
    rw [← heatCLM_eq_heat p _ (by linarith only [ht.1]),map_zero]
  rw [hu,h0,smul_zero,zero_add]
  calc
    _ ≤ ∫ r in (0:ℝ)..t, Real.exp (-γ*(t-r))*A := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ ?_)
        ((show Continuous (fun r => Real.exp (-γ*(t-r))*A) by fun_prop).intervalIntegrable _ _)
      intro r hr
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left ((norm_heat_le p (sub_nonneg.mpr hr.2) _).trans
        (hb r ⟨hr.1.le,hr.2.trans ht.2⟩)) (Real.exp_pos _).le
    _ ≤ _ := by
      have he := intervalIntegral.integral_comp_sub_left (fun x => Real.exp (-γ*x)) t
        (a := 0) (b := t)
      rw [sub_self,sub_zero] at he
      rw [intervalIntegral.integral_mul_const,he]
      exact (mul_le_mul_of_nonneg_right (int_exp_neg_le hγ) hA).trans_eq (by ring)

theorem energy_shift_comparison {u v g : ℝ → X} {w : X}
    (hT : 0 ≤ T) (hγ : 0 < γ) (hA : 0 ≤ A)
    (hu : mild p n 1 0 (Icc 0 T) w f u)
    (hv : mild p n 1 0 (Icc 0 T) w g v)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hb : ∀ x ∈ Icc 0 T, spatial p 0 (f x - g x - (-γ) • (u x - v x)) ≤
      A + γ/2 * spatial p 0 (u x - v x)) :
    ∀ x ∈ Icc 0 T, spatial p 0 (u x - v x) ≤ 2*A/γ := by
  have hm := mild_sub hu hv
  rw [sub_self] at hm
  have h := coefficients_mild (s := 0) (S := Icc (0:ℝ) T) zero_le_one (fun _ hx => hx.1) hm
  rw [map_zero] at h
  let z := fun t => coefficients p (u t - v t)
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) h.2.1.norm
  have hh : ‖z t‖ ≤ (A + γ/2 * ‖z t‖) / γ := by
    refine shifted_zero_bound hγ (by positivity) h
      ((coefficients p).continuous.comp_continuousOn (hf.sub hg)) ?_ ht
    intro x hx
    have h1 := hb x hx
    rw [← coefficients_norm,map_sub,map_smul,← coefficients_norm] at h1
    exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmax hx) (half_pos hγ).le))
  intro x hx
  rw [← coefficients_norm]
  refine (hmax hx).trans ?_
  rw [le_div_iff₀ hγ] at hh ⊢
  change ‖z t‖ * γ ≤ 2*A
  linarith only [hh]

end FoldExit.Incoming
