module

public import Solution.ArcTest.TrigonometricBound

@[expose] public section

/-! # Comparison for an elliptic equation with a differentiated source -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.ArcTest

set_option autoImplicit false

variable {f g u v y z A V H D M P F G : ℝ → ℝ}
  {s t x a b c d k l r ε δ α β σ η : ℝ}

open Real

def corrected (V A D : ℝ → ℝ) (x : ℝ) := V x - quotient A x * D x

lemma corrected_limit (hA : ContinuousAt A 0) (hV : Tendsto V (𝓝[>] 0) (𝓝 0))
    (hd : HasDerivAt D 0 0) (he : D 0 = 0) :
    Tendsto (corrected V A D) (𝓝[>] 0) (𝓝 0) := by
  have hs := (hasDerivAt_sin 0).tendsto_slope_zero_right
  have ht := hd.tendsto_slope_zero_right
  simp only [zero_add,sin_zero,cos_zero,he,sub_zero,smul_eq_mul] at hs ht
  have hh := hV.sub (((hA.tendsto.mono_left nhdsWithin_le_nhds).mul ht).div hs one_ne_zero)
  rw [mul_zero,zero_div,sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT stop_pos] with t ht
  have hp := sin_pos (Ioo_subset_Ioc_self ht)
  have h₁ := ht.1
  unfold corrected quotient
  simp only [Pi.div_apply]
  field_simp

lemma corrected_end (hc : close A) (he : V stop = 0) (hd : D stop = 1) :
    corrected V A D stop ≤ 1/128 := by
  have hh := (hc stop (right_mem_Ioc.mpr stop_pos)).1
  simp only [corrected,quotient,he,hd,stop,sin_pi_div_two,cos_pi_div_two,
    sub_zero,div_one,mul_one,zero_sub] at *
  exact neg_le_abs _ |>.trans hh

lemma corrected_impossible (hc : close A) (hA : ContinuousAt A 0)
    (hy : ContinuousOn y (Ioc 0 stop)) (hv : ContinuousOn V (Ioc 0 stop))
    (hd : ContinuousOn D (Ioc 0 stop)) (hV : Tendsto V (𝓝[>] 0) (𝓝 0))
    (he : HasDerivAt D 0 0) (h₀ : D 0 = 0) (h₁ : D stop = 1)
    (h₂ : V stop = 0) (h₃ : y stop = 0)
    (hh : ∀ x ∈ Ioo 0 stop, 1 - cos x ≤ D x ∧ HasDerivAt y (V x) x ∧
      ∃ k ∈ Icc (0:ℝ) (1/16), ∃ d, HasDerivAt D d x ∧
        HasDerivAt V (k*y x + quotient A x*d) x) : False := by
  have hq : ContinuousOn (quotient A) (Ioc 0 stop) := by
    intro x hx
    obtain ⟨a,ha,_⟩ := hc.bounds hx le_rfl
    exact ha.continuousAt.continuousWithinAt
  refine obstruction (z:=corrected V A D) (hv.sub (hq.mul hd)) hy
    (corrected_limit hA hV he h₀) (corrected_end hc h₂ h₁) h₃ ?_
  intro x hx
  obtain ⟨ht,hy,k,hk,d,hD,hv'⟩ := hh x hx
  obtain ⟨a,ha,h₁,h₂⟩ := hc.bounds (Ioo_subset_Ioc_self hx) ht
  refine ⟨_,_,k,hv'.sub (ha.mul hD),hy,hk,?_,?_⟩
  · linarith only [h₁]
  unfold corrected
  linarith only [h₂]

end FoldExit.ArcTest
