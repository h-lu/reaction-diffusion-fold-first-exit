module

public import Solution.Inner.AiryBand

public section

/-! # Damping and growth bounds to the left of a fixed Airy time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {k ν₀ c m d b χ K e a s t y : ℝ}

lemma Band.negative (u : Band k ν₀ c m d b χ K) (ht : 1 ≤ t) :
    wFun k ν₀ (-t) ≤ -Real.sqrt (ν₀/k)*Real.sqrt t ∧
    |wFun k ν₀ (-t)| ≤ 5*Real.sqrt t := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hk := u.kpos
  have hb := betaOf_pos hk u.npos
  have hm := logRate_lower (mul_pos hb ht₀).le
  have he : wFun k ν₀ (-t) = -(betaOf k ν₀/k)*logRate (betaOf k ν₀*t) := by
    rw [wFun,yFun,neg_mul_neg]
    change _ * (deriv standardAiry.ai _ / standardAiry.ai _) =
      _ * (-deriv standardAiry.ai _ / standardAiry.ai _)
    ring
  have hf : betaOf k ν₀/k * Real.sqrt (betaOf k ν₀) = Real.sqrt (ν₀/k) := by
    refine ((Real.sqrt_eq_iff_eq_sq (div_nonneg u.npos.le hk.le) (by positivity)).mpr ?_).symm
    rw [mul_pow,div_pow,Real.sq_sqrt hb.le]
    field_simp
    nlinarith only [betaOf_cube hk u.npos]
  rw [Real.sqrt_mul hb.le] at hm
  have h₁ : wFun k ν₀ (-t) ≤ -Real.sqrt (ν₀/k)*Real.sqrt t := by
    rw [he,← hf,neg_mul,neg_mul,neg_le_neg_iff,mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  refine ⟨h₁,?_⟩
  have h₂ : (4*k*t)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by linarith only [u.fold.1]) ht)
  have h₃ := (wFun_neg_bounds hk u.npos ht₀).1
  rw [abs_of_nonpos (h₁.trans (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))]
  linarith only [h₂,h₃,Real.one_le_sqrt.mpr ht,mul_le_mul_of_nonneg_right u.ratio (Real.sqrt_nonneg t)]

lemma Band.damping (u : Band k ν₀ c m d b χ K) (hs : s ≤ -64) :
    2*k*wFun k ν₀ s ≤ -4 := by
  have ht : 64 ≤ -s := by linarith only [hs]
  have h₁ := (u.negative (t := -s) (by linarith only [ht])).1
  rw [neg_neg] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ u.kpos.le
  have h₃ := mul_le_mul u.root.1
    (Real.le_sqrt_of_sq_le (by linarith only [ht] : (8:ℝ)^2 ≤ -s)) (by norm_num)
    (Real.sqrt_nonneg _)
  rw [root_ratio u.kpos u.npos] at h₃
  linarith only [h₂,h₃]

end FoldExit.Inner
