module

public import Solution.Incoming.UniformRoot
public import Solution.Incoming.MovingBarrier

@[expose] public section

/-! # The coercive estimate in the coefficient Hilbert space -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {v y d : X} {r : ℝ} {n : ℕ}

lemma coefficients_inner (p : Model) (x y : X) :
    inner ℝ (coefficients p x) (coefficients p y) =
      ∑' j, coef p x j * coef p y j := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  change coefficients p y j * coefficients p x j = _
  rw [coefficients_apply,coefficients_apply,mul_comm]

lemma value_in_range (ip : IncomingParams p) {v : X} (hv : ‖v‖ < ip.R_inc) (x : ℝ) :
    value p v x ∈ Icc (-ip.R_val) ip.R_val := by
  have := mu_pos ip.rp.fc.fb.hL one_pos
  have hs : Real.sqrt 2 ≤ Real.sqrt 2 * (1 + (μ p 1)⁻¹) :=
    le_mul_of_one_le_right (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity))
  apply abs_le.mp
  refine (value_abs_le ip.rp.fc.fb.hL v x).trans (le_trans ?_ ip.hR_val_cover.le)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))
    hv.le (norm_nonneg _) (by positivity)

def energyRate (p : Model) :=
  min ((5/12:ℝ) * Real.sqrt (4/11) / 2) (μ p 1/2) / 4

lemma energyRate_pos (hL : 0 < p.L) : 0 < energyRate p := by
  have := mu_pos hL one_pos
  unfold energyRate
  positivity

lemma RootField.coercivity (h : RootField ip n v)
    (hr : 0 < r) (hr1 : r ≤ 1) (hH : r/4 ≤ (buildChart ip.rp.fc n).height v)
    (hy : proj n y = y) (hd : lap p y d) :
    let g := buildChart ip.rp.fc n
    let U := fderiv ℝ (fun u => F p n 0 u v) (g.lower v)
    inner ℝ (coefficients p (d + U y)) (coefficients p y) ≤
      -(energyRate p * Real.sqrt r) * ‖coefficients p y‖^2 := by
  intro g U
  have h₁ := L2_coercive_lower ip.rp.fc n h.lower ((by positivity : 0 < r/4).trans_le hH)
    hy hd fun x _ => ip.hd1_small _ (value_in_range ip h.graph x) _ (value_in_range ip h.small x)
  rw [coefficients_inner,coefficients_norm]
  refine h₁.trans (mul_le_mul_of_nonneg_right (neg_le_neg ?_) (sq_nonneg _))
  have h₂ : Real.sqrt r ≤ 2 * Real.sqrt (g.height v) := by
    refine (Real.sqrt_le_sqrt (show r ≤ 4 * g.height v by linarith only [hH])).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num]
  let a := (5/12:ℝ) * Real.sqrt (4/11)
  have ha : 0 ≤ a := by unfold a; positivity
  rw [energyRate,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (le_min ?_ ?_) (by norm_num)
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans ?_
    refine le_trans ?_ (speed_deriv_a_lower_bounds ip.rp.fc n h.lower).1
    change a/2 * Real.sqrt r ≤ a * Real.sqrt (g.height v)
    linarith only [mul_le_mul_of_nonneg_left h₂ ha]
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)).trans
      (mul_le_of_le_one_right (div_nonneg (mu_nonneg _ _) (by norm_num)) (Real.sqrt_le_one.mpr hr1))

end FoldExit.Incoming
