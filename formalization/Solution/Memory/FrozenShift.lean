module

public import Solution.Memory.FrozenDifference

public section

/-! # Integrable error in the first-mode approximation of the frozen difference -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F₀ : PassageBox ip B m E}
variable {a b s t r T d c K L M δ ε : ℝ} {y y' W W' : ℝ → X} {ξ ξ' h i : X}
    {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ} {A : OperatorWindow ip}

lemma shift_kernel (hd : 0 < d) (_ht : 0 ≤ t) :
    t*Real.exp (-d*t) ≤ Real.exp (-(d/2)*t)*(2/d) := by
  have hl : t ≤ Real.exp (d/2*t)*(2/d) := by
    field_simp
    linarith only [Real.add_one_le_exp (t*d/2)]
  refine (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm,← Real.exp_add,show d/2*t+ -d*t= -(d/2)*t by ring]

lemma shifted_error (hd : 0 < d) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hm : mild p 0 1 0 (Icc 0 t) ξ W y) (hc : ContinuousOn W (Icc 0 t))
    (ha : c ≤ -d) (hf : ∀ r ∈ Icc 0 t, ‖W r-c • y r‖ ≤ Real.exp (-d*r)*K) :
    ‖y t-Real.exp (c*t) • heat p t ξ‖ ≤ Real.exp (-(d/2)*t)*(2/d*K) := by
  have he := mild_shift (m := c) ht hm hc t (right_mem_Icc.mpr ht)
  rw [sub_zero] at he
  rw [he,add_sub_cancel_left]
  refine le_trans (b := ∫ _r in (0:ℝ)..t, Real.exp (-d*t)*K) ?_ ?_
  · apply intervalIntegral.norm_integral_le_of_norm_le ht _ intervalIntegrable_const
    apply ae_of_all _
    intro r hr
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left
      ((norm_heat_le p (sub_nonneg.mpr hr.2) _).trans (hf r ⟨hr.1.le,hr.2⟩))
      (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hr.2)])) hK
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (shift_kernel hd ht) hK

end FoldExit.Memory
