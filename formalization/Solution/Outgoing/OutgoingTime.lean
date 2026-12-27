module

public import Solution.Outgoing.OutgoingTaylor

@[expose] public section

/-! # Physical time along the frozen outgoing branch -/

noncomputable section
open scoped ContDiff
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {a b C x t : ℝ} {f T o : ℝ → ℝ}

def flightTime (f : ℝ → ℝ) (b x : ℝ) := ∫ y in b..x, (f y)⁻¹

lemma flightTime_deriv (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 4 f x)
    (hp : ∀ x ∈ Ioc a b, 0 < f x) (hx : x ∈ Ioc a b) :
    HasDerivAt (flightTime f b) (f x)⁻¹ x := by
  have hc : ContinuousOn (fun z => (f z)⁻¹) (Icc x b) := by
    intro y hy
    have h₁ : y ∈ Ioc a b := ⟨hx.1.trans_le hy.1,hy.2⟩
    exact ((hf y (Ioc_subset_Icc_self h₁)).continuousAt.inv₀ (hp y h₁).ne').continuousWithinAt
  have h₀ := hf x (Ioc_subset_Icc_self hx)
  have hn : ∀ᶠ y in 𝓝 x, ContinuousAt (fun z => (f z)⁻¹) y := by
    filter_upwards [h₀.eventually (by simp),h₀.continuousAt.eventually
      (lt_mem_nhds (hp x hx))] with y hy he
    exact hy.continuousAt.inv₀ (ne_of_gt he)
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hn
  have hc' : ContinuousOn (fun z => (f z)⁻¹) U := fun _ hy => (hU hy).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable_of_Icc hx.2).symm
    (hc'.stronglyMeasurableAtFilter ho x hu) (h₀.continuousAt.inv₀ (hp x hx).ne')

lemma flightTime_strict (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 4 f x)
    (hp : ∀ x ∈ Ioc a b, 0 < f x) :
    StrictMonoOn (flightTime f b) (Ioc a b) := by
  have h := fun x (hx : x ∈ Ioc a b) => flightTime_deriv hf hp hx
  refine strictMonoOn_of_deriv_pos (convex_Ioc a b)
    (fun _ hx => (h _ hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [(h x (interior_subset hx)).deriv]
  exact inv_pos.mpr (hp _ (interior_subset hx))

lemma speed_linear (hab : a < b) (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 4 f x)
    (h₀ : f a = 0) : ∃ C > (0:ℝ), ∀ x ∈ Ioc a b, f x ≤ C*(x-a) := by
  have hc : ContinuousOn (deriv f) (Icc a b) :=
    fun y hy => (((hf y hy).fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 4)).clm_apply
      (contDiffAt_const (c := (1:ℝ)))).continuousAt.continuousWithinAt
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|M|+1,by positivity,?_⟩
  intro x hx
  have hd := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hf y hy).differentiableAt (by norm_num)) hm
    (left_mem_Icc.mpr hab.le) (Ioc_subset_Icc_self hx)
  rw [h₀,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hx.1)] at hd
  exact (le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (sub_nonneg.mpr hx.1.le)))

end FoldExit.Outgoing
