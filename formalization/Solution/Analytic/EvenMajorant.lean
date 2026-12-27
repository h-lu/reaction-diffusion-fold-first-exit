module

public import Solution.Analytic.CappedWeight

public section

/-! # Domination by the convolution of weighted absolute coefficients -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
variable {p : Model} {n k j l : ℕ} {r t s a b c R M A C L K : ℝ} {u v w y : X}

lemma even_majorant (p : Model) (r t : ℝ) (u : X) (i : ℤ) :
    evenCoef (coef p (magnitude (boost r t u))) i =
      weight r t i.natAbs * |evenCoef (coef p u) i| := by
  have hc (j : ℕ) : coef p (magnitude (boost r t u)) j = weight r t j * |coef p u j| := by
    rw [coef,coef,magnitude_at,boost_at,abs_mul,abs_of_pos (weight_pos _ _ _),abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _),mul_div_assoc]
  unfold evenCoef
  split_ifs with hi
  · subst i; exact hc 0
  rw [hc,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),mul_div_assoc]

lemma even_sum (hL : 0 < p.L) (u v : X) (j : ℕ) :
    Summable fun i : ℤ => evenCoef (coef p u) i * evenCoef (coef p v) ((j:ℤ)-i) := by
  have hu := summable_abs_evenCoef (summable_abs_coef hL u)
  have hv := summable_abs_evenCoef (summable_abs_coef hL v)
  refine (hu.mul_right (∑' i : ℤ, |evenCoef (coef p v) i|)).of_norm_bounded ?_
  intro i
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hv.le_tsum _ (fun _ _ => abs_nonneg _)) (abs_nonneg _)

lemma even_weight (hL : 0 < p.L) (hr : 0 ≤ r) (ht : 0 ≤ t) (u v : X) (j : ℕ) :
    weight r t j * |evenConv (evenCoef (coef p u)) (evenCoef (coef p v)) j| ≤
      evenConv (evenCoef (coef p (magnitude (boost r t u))))
        (evenCoef (coef p (magnitude (boost r t v)))) j := by
  unfold evenConv
  rw [← Real.norm_eq_abs]
  have hu := even_sum hL u v j
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hu.norm) (weight_pos r t j).le).trans ?_
  rw [← tsum_mul_left]
  refine (hu.norm.mul_left _).tsum_le_tsum ?_ (even_sum hL _ _ j)
  intro i
  rw [Real.norm_eq_abs,abs_mul,even_majorant,even_majorant,
    mul_mul_mul_comm (weight _ _ i.natAbs)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact weight_triangle hr ht (by omega)

lemma product_at (hL : 0 < p.L) (u v : X) (j : ℕ) :
    specMul p u v j = Real.sqrt (q p j) * cosConv (coef p u) (coef p v) j :=
  bundle_apply_of_mem ((specMul_bound hL zero_le_one u v (by simpa using summable_sq u)
    (by simpa using summable_sq v)).2 le_rfl).1 j

lemma product_majorant (hL : 0 < p.L) (hr : 0 ≤ r) (ht : 0 ≤ t) (u v : X) :
    ‖boost r t (specMul p u v)‖ ≤
    ‖specMul p (magnitude (boost r t u)) (magnitude (boost r t v))‖ := by
  apply compare_norm
  intro j
  rw [boost_at,product_at hL,product_at hL,cosConv,cosConv]
  apply le_trans _ (le_abs_self _)
  have hc : 0 ≤ (if j = 0 then (1:ℝ) else Real.sqrt 2) := by split <;> positivity
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (weight_pos _ _ _),mul_left_comm,mul_left_comm (weight r t j)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (even_weight hL hr ht u v j) hc)
    (Real.sqrt_nonneg _)

lemma boost_mul (hL : 0 < p.L) (hr : 0 ≤ r) (ht : 0 ≤ t) (u v : X) :
    ‖boost r t (specMul p u v)‖ ≤ Dual.cost p 0 * ‖boost r t u‖ * ‖boost r t v‖ := by
  have h (w : X) : Sob p 0 (magnitude w) ‖w‖ := sob_zero.mpr (magnitude_norm w).le
  exact (product_majorant hL hr ht u v).trans ((sob_product hL (h _) (h _)).norm.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Dual.cost_le p le_rfl)
      (norm_nonneg _)) (norm_nonneg _)))

end FoldExit.Analytic
