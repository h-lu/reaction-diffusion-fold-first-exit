module

public import Solution.Outgoing.StableFlow

public section

/-! # Exponential decay of mean-zero perturbations -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {p : Model} {n : ℕ} {A : ℝ → X →L[ℝ] X} {s t T C : ℝ} {u v : X}
    {y z f : ℝ → X}

lemma heat_mean_zero (p : Model) (hu : avg u = 0) (ht : 0 ≤ t) :
    ‖heat p t u‖ ≤ Real.exp (-μ p 1*t) * ‖u‖ := by
  simpa only [Q,hu,flat_zero,sub_zero] using norm_heat_Q_le p ht u

lemma damped_integral (h : StableFlow p n A)
    (h₀ : avg u = 0) (hm : mild p n 1 s (Icc s 0) u (fun x => A x (y x)) y)
    (ht : t ∈ Icc s 0) :
    ‖y t‖ ≤ Real.exp (-μ p 1*(t-s))*‖u‖ +
      ∫ x in s..t, Real.exp (-μ p 1*(t-x)) * (μ p 1/2*‖y x‖) := by
  obtain ⟨_,_,he⟩ := hm.2.2 t ht
  simp only [one_mul] at he
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (heat_mean_zero p h₀ (sub_nonneg.mpr ht.1)) ?_)
  have hc : ContinuousOn (fun x => Real.exp (-μ p 1*(t-x)) * (μ p 1/2*‖y x‖)) (Icc s t) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
      (continuousOn_const.mul (hm.2.1.mono (Icc_subset_Icc_right ht.2)).norm)
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ ?_)
    (hc.intervalIntegrable_of_Icc ht.1)
  intro x hx
  have hx₀ := hx.2.trans ht.2
  have h₁ := heat_mean_zero p (h.mean x hx₀ (y x)) (sub_nonneg.mpr hx.2)
  exact h₁.trans (mul_le_mul_of_nonneg_left (((A x).le_opNorm (y x)).trans
    (mul_le_mul_of_nonneg_right (h.bound x hx₀) (norm_nonneg _))) (Real.exp_pos _).le)

theorem StableFlow.decay (h : StableFlow p n A)
    (h₀ : avg u = 0) (hm : mild p n 1 s (Icc s 0) u (fun x => A x (y x)) y)
    (ht : t ∈ Icc s 0) :
    ‖y t‖ ≤ Real.exp (-(μ p 1/2)*(t-s))*‖u‖ := by
  have hs := ht.1.trans ht.2
  have h₁ := gronwall_forcing_exp (u := fun x => Real.exp (μ p 1*x)*‖y x‖)
    (g := fun _ => 0) (A := Real.exp (μ p 1*s)*‖u‖) hs (half_pos h.gap)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hm.2.1.norm)
    continuousOn_const (by
      intro x hx
      have h₂ := mul_le_mul_of_nonneg_left (damped_integral h h₀ hm hx) (Real.exp_pos (μ p 1*x)).le
      rw [mul_add,← mul_assoc,← Real.exp_add,show μ p 1*x + -μ p 1*(x-s) = μ p 1*s by ring,
        ← intervalIntegral.integral_const_mul] at h₂
      rw [intervalIntegral.integral_zero,add_zero,← intervalIntegral.integral_const_mul]
      refine h₂.trans_eq (congrArg (_+·) (intervalIntegral.integral_congr ?_))
      intro r _
      dsimp only
      rw [← mul_assoc,← Real.exp_add,show μ p 1*x + -μ p 1*(x-r) = μ p 1*r by ring]
      ring) t ht
  simp only [mul_zero,intervalIntegral.integral_zero,add_zero] at h₁
  apply le_of_mul_le_mul_left _ (Real.exp_pos (μ p 1*t))
  refine h₁.trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
  congr 2
  ring

end FoldExit.Outgoing
