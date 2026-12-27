module

public import Solution.Inner.ExpansionFamily

@[expose] public section

/-! # Primitive of the squared Airy solution and its limit on the left -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F : PassageBox ip B m E}
variable {k ν₀ c d b b' χ K s t r T T' : ℝ} {α : ℝ}

lemma airy_rate (hk : 0 < k) (hν : 0 < ν₀) (hs : s < delayOf k ν₀) :
    deriv (wFun k ν₀) s = betaOf k ν₀^2/k*
      (logRate (-betaOf k ν₀*s)^2-(-betaOf k ν₀*s)) := by
  let β := betaOf k ν₀
  have hw : wFun k ν₀ s = -(β/k)*logRate (-β*s) := by
    unfold wFun logRate yFun
    rw [neg_div,neg_mul_neg]
    rfl
  rw [(hasDerivAt_wFun hk hν hs).deriv,hw]
  change k * (-(β/k)*logRate (-β*s))^2+ν₀*s = β^2/k*(logRate (-β*s)^2-(-β*s))
  have hc : β^3 = k*ν₀ := betaOf_cube hk hν
  field_simp
  linear_combination -s * hc

lemma rate_left (hs : 1 ≤ s) : logRate s ^ 2 - s ∈ Icc (0:ℝ) 1 := by
  have hp := zero_le_one.trans hs
  have hl := logRate_lower hp
  have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
  have h₂ := pow_le_pow_left₀ ((Real.sqrt_nonneg _).trans hl) (logRate_upper hs) 2
  rw [Real.sq_sqrt hp] at h₁
  rw [Real.sq_sqrt (add_nonneg hp zero_le_one)] at h₂
  exact ⟨sub_nonneg.mpr h₁,by linarith only [h₂]⟩

def primitive (k ν₀ s : ℝ) := yFun k ν₀ s ^ 2 * deriv (wFun k ν₀) s

lemma primitive_deriv (hk : 0 < k) (hν : 0 < ν₀) (hs : s < delayOf k ν₀) :
    HasDerivAt (primitive k ν₀) (yFun k ν₀ s^2*ν₀) s := by
  refine ((band_y_deriv hk hν hs).mul (hasDerivAt_wFun_deriv hk hν hs)).congr_deriv ?_
  ring

lemma primitive_zero (hk : 0 < k) (hν : 0 < ν₀) :
    Tendsto (primitive k ν₀) atBot (𝓝 0) := by
  have hx : Tendsto (fun s : ℝ => -betaOf k ν₀*s) atBot atTop :=
    (tendsto_const_mul_atTop_of_neg (neg_lt_zero.mpr (betaOf_pos hk hν))).mpr tendsto_id
  have hy : Tendsto (yFun k ν₀) atBot (𝓝 0) := standardAiry_ok.2.2.1.comp hx
  have hu := (hy.pow 2).mul_const (betaOf k ν₀^2/k)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hx.eventually (eventually_ge_atTop 1),eventually_lt_atBot (delayOf k ν₀)]
      with s hs ht
    rw [primitive,airy_rate hk hν ht]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (rate_left hs).1)
  filter_upwards [hx.eventually (eventually_ge_atTop 1),eventually_lt_atBot (delayOf k ν₀)]
    with s hs ht
  rw [primitive,airy_rate hk hν ht]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (rate_left hs).2)
    (sq_nonneg _)

end FoldExit.Memory
