module

public import Solution.PoleData.PoleScaling

public section

/-! # Rescaling the Airy primitive on the negative half-line and the derivative -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.PoleData
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp FoldExit.CoeffError
open MeasureTheory
variable {q q' : ScalarData} {k μ t s r c m d b A C M K L x y : ℝ}
variable {ι : Type} {s₀ a₁ a₂ b₁ b₂ : ι → ℝ} {Q Q' : ι → ScalarData}

lemma dilate_integral (g : ℝ → ℝ) (s : ℝ) (hb : 0 < b) :
    (∫ x in Iic s, g (b*x)) = b⁻¹*(∫ x in Iic (b*s), g x) := by
  rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Iic,
    ← smul_eq_mul,← abs_of_pos (inv_pos.mpr hb),← Measure.integral_comp_mul_left]
  congr 1
  funext x
  simp only [indicator,mem_Iic,mul_le_mul_iff_right₀ hb]

lemma primitive_scale (hk : 0 < q.k) (hv : 0 < q.ν) (hs : s < q.pole) :
    q.Z s = (frequency q)⁻¹*(normal q).Z (frequency q*s) := by
  let f := reference (cubicScale q) (q.m/q.k) (q.d/q.k) (constantMode q)
  have he : (∫ x in Iic s, scalarIntegrand q.k q.ν q.c q.m q.d q.b q.χ x) =
      (frequency q)⁻¹*∫ x in Iic (frequency q*s), f x := by
    rw [← dilate_integral f s (betaOf_pos hk hv)]
    exact setIntegral_congr_fun measurableSet_Iic fun x hx => source_scale hk hv
      ((show x ≤ s from hx).trans_lt hs)
  rw [ScalarData.Z,zFun,he,y_scale q s,mul_div_assoc]
  rfl

lemma derivative_scale (hk : 0 < q.k) (hv : 0 < q.ν) (hs : s < q.pole) :
    deriv q.W s = (frequency q)^2/q.k * deriv (wFun 1 1) (frequency q*s) := by
  have hd := (hasDerivAt_wFun one_pos one_pos (dilate_left hk hv hs)).deriv
  rw [ScalarData.W,(hasDerivAt_wFun hk hv hs).deriv,w_scale q s,hd]
  have hb : frequency q^3 = q.k*q.ν := betaOf_cube hk hv
  unfold slopeRatio
  field_simp
  linear_combination -s*hb

lemma dilate_filter (hk : 0 < q.k) (hv : 0 < q.ν) :
    Tendsto (fun s => frequency q*s) (𝓝[<] q.pole) (𝓝[<] (delayOf 1 1)) := by
  have hb : 0 < frequency q := betaOf_pos hk hv
  have he : frequency q*q.pole = delayOf 1 1 := by
    rw [delayOf,frequency_one,div_one,ScalarData.pole,delayOf]
    exact mul_div_cancel₀ _ hb.ne'
  have hi : Tendsto (fun s : ℝ => s) (𝓝[<] q.pole) (𝓝 q.pole) := nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨he ▸ hi.const_mul (frequency q),?_⟩
  exact eventually_mem_nhdsWithin.mono fun s hs => dilate_left hk hv hs

end FoldExit.PoleData
