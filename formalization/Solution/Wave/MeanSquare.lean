module

public import Solution.Wave.ScalarWindow

public section

/-! # Integrating pointwise estimates in the energy norm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wave
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate MeasureTheory
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t s T C c K E : ℝ} {n k : ℕ} {x y : Input} {m : Family} {z z' : Contact}
    {r r' : Run} {v w : X} {u u' f g : ℝ → X} {d : ℝ → ℝ}
variable {R L M a b δ α l σ : ℝ} {u₀ v₀ : X}

lemma average_eq (hL : 0 < p.L) (u : X) :
    (∫ x in -(p.L/2)..p.L/2, value p u x) / p.L = avg u := by
  simpa only [analysis,mode_zero,q_zero,Real.sqrt_one,one_mul,mul_one,avg]
    using analysis_value_eq hL u 0

lemma mean_from_squares (hL : 0 < p.L) (u v w : X)
    (h : ∀ x ∈ domK p, value p u x ^ 2/4 - M*value p v x ^ 2 ≤ value p w x) :
    spatial p 0 u ^ 2/4 - M*spatial p 0 v ^ 2 ≤ avg w := by
  have h₁ := ((continuous_value hL u).pow 2).div_const 4
  have h₂ := continuous_const (y := M) |>.mul ((continuous_value hL v).pow 2)
  have ht := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [hL] : -(p.L/2) ≤ p.L/2)
    ((h₁.sub h₂).intervalIntegrable _ _) ((continuous_value hL w).intervalIntegrable _ _) h
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply] at ht
  erw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_div,intervalIntegral.integral_const_mul] at ht
  rw [energy_parseval hL,energy_parseval hL,← average_eq hL]
  rw [div_right_comm _ p.L 4,← mul_div_assoc,← sub_div]
  exact div_le_div_of_nonneg_right ht hL.le

lemma energy_from_squares (hL : 0 < p.L) (hM : 0 ≤ M) (u v w : X)
    (h : ∀ x ∈ domK p, |value p w x| ≤ M * max |value p u x| |value p v x|) :
    spatial p 0 w ≤ M * (spatial p 0 u + spatial p 0 v) := by
  have h₁ := (continuous_value hL u).pow 2
  have h₂ := (continuous_value hL v).pow 2
  have h₃ := (continuous_value hL w).pow 2
  have ht := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [hL] : -(p.L/2) ≤ p.L/2)
    (h₃.intervalIntegrable _ _) ((continuous_const (y := M^2) |>.mul
      (h₁.add h₂)).intervalIntegrable _ _)
  have he : ∀ x ∈ domK p, value p w x ^ 2 ≤ M^2 * (value p u x ^ 2 + value p v x ^ 2) := by
    intro x hx
    have hb := pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
    rw [sq_abs,mul_pow] at hb
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rcases max_choice |value p u x| |value p v x| with hh|hh
    · rw [hh,sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [hh,sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)
  specialize ht he
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply] at ht
  erw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)] at ht
  have hu := spatial_nonneg p 0 u
  have hv := spatial_nonneg p 0 v
  refine le_of_sq_le_sq ?_ (mul_nonneg hM (add_nonneg hu hv))
  rw [mul_pow]
  refine le_trans (b := M^2 * (spatial p 0 u ^ 2 + spatial p 0 v ^ 2)) ?_
    (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hu hv]) (sq_nonneg _))
  rw [energy_parseval hL,energy_parseval hL,energy_parseval hL,← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht hL.le

lemma reaction_value (hL : 0 < p.L) {f : Reaction} {x : ℝ}
    (hd : ∀ x ∈ domK p, ContinuousAt f (value p v x,value p w x,e))
    (hm : Memℓp (pointwise p f e v w) 2) (hx : x ∈ domK p) :
    value p (bundle (pointwise p f e v w)) x = f (value p v x,value p w x,e) := by
  refine value_analysis_eq hL ?_ hm x hx
  intro y hy
  exact ((hd y hy).comp (f := fun t => (value p v t,value p w t,e))
    ((continuous_value hL v).continuousAt.prodMk
      ((continuous_value hL w).continuousAt.prodMk continuousAt_const))).continuousWithinAt

end FoldExit.Wave
