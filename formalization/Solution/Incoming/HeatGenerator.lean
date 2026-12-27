module

public import Solution.Incoming.CoordinateEstimate

@[expose] public section

/-! # Controlling the generator by one heat increment -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {s t T y B M d : ℝ} {q : X} {V : ℝ → X}

lemma exp_generator {m : ℝ} (hm : 0 ≤ m) (hd : 0 < d) :
    |Real.exp (-m*d)*m| ≤ d⁻¹ * |1-Real.exp (-m*d)| := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (m*d)) (Real.exp_pos (-m*d)).le
  rw [← Real.exp_add,show m*d + -m*d = 0 by ring,Real.exp_zero] at h
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hm),le_inv_mul_iff₀ hd]
  exact le_trans (by linarith only [h] : d*(Real.exp (-m*d)*m) ≤ 1-Real.exp (-m*d))
    (le_abs_self _)

def heatGenerator (p : Model) (d : ℝ) (q : X) :=
  bundle (fun j => Real.exp (-μ p j*d)*μ p j*q j)

lemma generator_dom (p : Model) (hd : 0 < d) (q : X) (j : ℕ) :
    |Real.exp (-μ p j*d)*μ p j*q j| ≤ d⁻¹ * |(q-heat p d q) j| := by
  simp only [lp.coeFn_sub,Pi.sub_apply,heat_apply p d hd.le]
  rw [← one_sub_mul,abs_mul,abs_mul (1 - _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_generator (mu_nonneg p j) hd) (abs_nonneg _)

lemma heatGenerator_apply (p : Model) (hd : 0 < d) (q : X) (j : ℕ) :
    heatGenerator p d q j = Real.exp (-μ p j*d)*μ p j*q j :=
  bundle_apply_of_mem (memℓp_of_le_mul (inv_nonneg.mpr hd.le) (generator_dom p hd q)) j

lemma sqrt_delta (hy : y < t) (ht : t ≤ T) :
    |Real.sqrt (T-y)-Real.sqrt (T-t)| ≤ Real.sqrt (t-y) := by
  have h := Real.sqrt_le_sqrt (sub_le_sub_left hy.le T)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  apply Real.le_sqrt_of_sq_le
  have hs := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (T-t))
  rw [Real.mul_self_sqrt (sub_nonneg.mpr ht)] at hs
  nlinarith only [hs,Real.sq_sqrt (sub_nonneg.mpr ht),Real.sq_sqrt (sub_nonneg.mpr (hy.le.trans ht))]

lemma weighted_generator (hy : y < t) (ht : t ≤ T)
    (hq : ∀ r, 0 ≤ r → ‖heat p r q - q‖ ≤ Real.sqrt r * B) :
    ‖(Real.sqrt (T-y)-Real.sqrt (T-t)) • heatGenerator p (t-y) q‖ ≤ B := by
  have hd := sub_pos.mpr hy
  have hG : ‖heatGenerator p (t-y) q‖ ≤ (t-y)⁻¹ * ‖q-heat p (t-y) q‖ :=
    norm_bundle_le_of_le_mul (inv_nonneg.mpr hd.le) (generator_dom p hd q)
  rw [norm_sub_rev] at hG
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul (sqrt_delta hy ht) (hG.trans (mul_le_mul_of_nonneg_left (hq _ hd.le)
    (inv_nonneg.mpr hd.le))) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  calc
    _ = (Real.sqrt (t-y)*Real.sqrt (t-y))*((t-y)⁻¹*B) := by ring
    _ = B := by rw [Real.mul_self_sqrt hd.le,mul_inv_cancel_left₀ hd.ne']

end FoldExit.Incoming
