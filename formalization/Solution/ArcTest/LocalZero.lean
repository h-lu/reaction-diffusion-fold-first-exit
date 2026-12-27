module

public import Solution.ArcTest.ArcEquation

public section

/-! # Local vanishing forced by the family of cosine tests -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.ArcTest

set_option autoImplicit false

variable {f g u v y z A V H D M P F G : ℝ → ℝ}
  {s t x a b c d k l r ε δ α β σ η : ℝ}

lemma primitive (hc : ∀ᶠ x in 𝓝 (0:ℝ), ContinuousAt F x) :
    ∃ H : ℝ → ℝ, H 0 = 0 ∧ ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt H (F x) x := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hc
  refine ⟨fun x => ∫ t in (0:ℝ)..x, F t,by simp,?_⟩
  have hr : 0 ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ,hδ⟩
  have hd (x) (hx : x ∈ Ioo (-δ) δ) : ContinuousAt F x := h (by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    exact abs_lt.mpr hx)
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  refine intervalIntegral.integral_hasDerivAt_right (ContinuousOn.intervalIntegrable ?_)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hd _ hx) (hd _ hx)
  intro y hy
  exact (hd y ((ordConnected_Ioo.uIcc_subset hr hx) hy)).continuousWithinAt

lemma throughout {P : ℝ → Prop} (he : ∀ᶠ x in 𝓝 (0:ℝ), P x) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ r ∈ Icc (0:ℝ) 1, P (s*r) := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with s hs r hr
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hs
  apply h
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hr.2).trans_lt hs

theorem local_zero (hc : ∀ᶠ x in 𝓝 (0:ℝ), ContinuousAt F x) (hz : F 0 = 0)
    (he : ∀ᶠ s in 𝓝[≠] (0:ℝ), Nonempty (Experiment F s)) :
    ∀ᶠ x in 𝓝 (0:ℝ), F x = 0 := by
  obtain ⟨H,h₀,hd⟩ := primitive hc
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), H x = 0 := by
    by_contra hn
    have ht := hd.self_of_nhds
    rw [hz] at ht
    have hf := peak_near h₀ ht (hd.mono fun _ hx => hx.continuousAt) hn
    obtain ⟨s,hp,⟨e⟩,hs⟩ := (hf.and_eventually (he.and
      ((throughout hd).filter_mono nhdsWithin_le_nhds))).exists
    exact hp.impossible h₀ hs e
  filter_upwards [hd,eventually_eventually_nhds.mpr hh] with x hx he
  have hzero : HasDerivAt H 0 x :=
    (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he
  exact hx.unique hzero

end FoldExit.ArcTest
