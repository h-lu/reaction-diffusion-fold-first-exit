module

public import Solution.Inner.AiryGrowth
public import Solution.Inner.WeightedModes

public section

/-! # Derivative majorants with a vanishing primitive at minus infinity -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {k ν₀ c m d b χ K e a s t y : ℝ}

lemma abs_majorant {f g : ℝ → ℝ} (hst : s ≤ t) (hc : ContinuousOn f (Icc s t))
    (hh : ContinuousOn g (Icc s t)) (hd : ∀ y ∈ Ioo s t, ∃ v w,
      HasDerivAt f v y ∧ HasDerivAt g w y ∧ |v| ≤ w) :
    |f t-f s| ≤ g t-g s := by
  have h₁ := scalar_majorant hst hc hh (by
    intro y hy
    obtain ⟨v,w,hv,hw,h⟩ := hd y hy
    exact ⟨_,_,hv,hw,(le_abs_self _).trans h⟩)
  have h₂ := scalar_majorant hst hc.neg hh (by
    intro y hy
    obtain ⟨v,w,hv,hw,h⟩ := hd y hy
    exact ⟨_,_,hv.neg,hw,(neg_le_abs _).trans h⟩)
  simp only [Pi.neg_apply] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂],h₁⟩

lemma tail_majorant {f g : ℝ → ℝ} (hf : Tendsto f atBot (𝓝 0))
    (hp : ∀ y ≤ t, 0 ≤ g y)
    (hd : ∀ y ≤ t, ∃ v w, HasDerivAt f v y ∧ HasDerivAt g w y ∧ |v| ≤ w) :
    |f t| ≤ g t := by
  have hv := (hf.const_sub (f t)).abs
  rw [sub_zero] at hv
  apply le_of_tendsto hv
  filter_upwards [eventually_le_atBot t] with s hs
  have hc : ContinuousOn f (Icc s t) := fun y hy =>
    (hd y hy.2).choose_spec.choose_spec.1.continuousAt.continuousWithinAt
  have hh : ContinuousOn g (Icc s t) := fun y hy =>
    (hd y hy.2).choose_spec.choose_spec.2.1.continuousAt.continuousWithinAt
  exact (abs_majorant hs hc hh (fun y hy => hd y hy.2.le)).trans (sub_le_self _ (hp s hs))

end FoldExit.Inner
