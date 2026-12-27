module

public import Solution.Incoming.MemoryTail
public import Solution.Incoming.EnergyNorm
public import Solution.PDE.StrongMild

@[expose] public section

/-! # Auxiliary scales used to propagate the initial layer

With ε = x^16, take the matching slow time x^4 and truncate the
memory at physical time 1/x. The extra half power available in
the zero-norm estimate permits a half-Hölder semigroup bound.
-/

noncomputable section
open Set MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

variable {x e t c M C B : ℝ}

structure MatchScale (e t x : ℝ) : Prop where
  pos : 0 < x
  small : x ≤ 1/2
  parameter : e = x^16
  time : e*t = x^4

lemma MatchScale.unit (h : MatchScale e t x) : x ≤ 1 := h.small.trans (by norm_num)

lemma MatchScale.order (h : MatchScale e t x) {m n : ℕ} (hmn : m ≤ n) :
    x^n ≤ x^m := pow_le_pow_of_le_one h.pos.le h.unit hmn

lemma MatchScale.parameter_pos (h : MatchScale e t x) : 0 < e :=
  h.parameter.symm ▸ pow_pos h.pos 16

lemma MatchScale.early (h : MatchScale e t x) : e*x⁻¹ ≤ x^14 := by
  rw [h.parameter,show x^16*x⁻¹ = x^15 by field_simp [h.pos.ne']]
  exact h.order (by decide)

lemma MatchScale.separated (h : MatchScale e t x) : e*x⁻¹ ≤ e*t/2 := by
  rw [h.time]
  refine h.early.trans ((h.order (m := 5) (by decide)).trans ?_)
  rw [pow_succ,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h.small (pow_nonneg h.pos.le _)

lemma MatchScale.window (h : MatchScale e t x) : x⁻¹ ≤ t := by
  apply (mul_le_mul_iff_right₀ h.parameter_pos).mp
  rw [h.time]
  exact h.early.trans (h.order (by decide))

lemma exp_fourth (hc : 0 < c) (hx : 0 < x) :
    Real.exp (-c*x⁻¹) ≤ 24/c^4*x^4 := by
  rw [neg_mul,Real.exp_neg]
  have h := Real.pow_div_factorial_le_exp (c*x⁻¹) (by positivity : 0 ≤ c*x⁻¹) 4
  norm_num [Nat.factorial] at h
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by positivity) h).trans_eq (by field_simp)

lemma MatchScale.propagate (h : MatchScale e t x) (p : Model) {s : ℝ} (hs : s ∈ Icc 0 x⁻¹)
    {u w : X} (hw : ‖w‖ ≤ M) (hu : spatial p 0 (u-w) ≤ C*x^7) :
    ‖heat p (e*t-e*s) u - heat p (e*t) w‖ ≤ (2*C+2*M)*x^5 := by
  have hx := h.pos
  have he := h.parameter_pos
  have h₁ := mul_le_mul_of_nonneg_left hs.2 he.le
  have h₂ := h₁.trans h.early
  have h₃ := h₁.trans h.separated
  have hθ : 0 < e*t := h.time.symm ▸ pow_pos hx 4
  have hp : 0 < e*t-e*s := by linarith only [h₃,hθ]
  have h₄ : x^4 ≤ 2*(e*t-e*s) := by linarith only [h₃,h.time]
  have h₅ : Real.sqrt (e*t-(e*t-e*s)) ≤ x^7 := by
    rw [sub_sub_cancel]
    exact (Real.sqrt_le_sqrt h₂).trans_eq (by
      rw [show x^14 = (x^7)^2 by ring,Real.sqrt_sq (by positivity)])
  have h₆ : x^2/2 ≤ Real.sqrt (e*t-e*s) :=
    (Real.le_sqrt (by positivity) hp.le).mpr (by nlinarith only [h₄,pow_pos hx 4])
  have h₇ : Real.sqrt (e*t-(e*t-e*s)) / Real.sqrt (e*t-e*s) ≤ 2*x^5 :=
    (div_le_div₀ (by positivity) h₅ (by positivity) h₆).trans_eq (by field_simp)
  have h₈ : 1 + (2*(e*t-e*s))⁻¹ ^ (1/2:ℝ) ≤ 2/(x^2) := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_inv]
    have h₉ : x^2 ≤ Real.sqrt (2*(e*t-e*s)) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      convert h₄ using 1
      ring
    have h₁₀ := one_div_le_one_div_of_le (by positivity) h₉
    rw [one_div,one_div] at h₁₀
    refine (add_le_add le_rfl h₁₀).trans ?_
    have hxx : x^2 ≤ 1 := pow_le_one₀ hx.le h.unit
    field_simp
    linarith only [hxx]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (heat p (e*t-e*s) w) _).trans ?_
  rw [← heatCLM_eq_heat p _ hp.le,← heatCLM_eq_heat p _ hp.le,← map_sub,
    heatCLM_eq_heat,heatCLM_eq_heat,norm_sub_rev (heat p (e*t-e*s) w)]
  have h₉ := norm_heat_sub_heat_le (p := p) zero_lt_one hp
    (sub_le_self (e*t) (mul_nonneg he.le hs.1)) w
  rw [one_mul,one_mul] at h₉
  have hn : 0 ≤ spatial p 0 (u-w) := by rw [← coefficients_norm]; exact norm_nonneg _
  refine (add_le_add ((norm_heat_le_spatial_zero hp (u-w)).trans
    (mul_le_mul h₈ hu hn (by positivity))) (h₉.trans (mul_le_mul h₇ hw
      (norm_nonneg _) (by positivity)))).trans_eq ?_
  field_simp

end FoldExit.Incoming
