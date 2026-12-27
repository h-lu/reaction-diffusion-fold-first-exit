module

public import Solution.Analytic.GraphMaximum

public section

/-! # Exponential weights commute with the projected graph equation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
variable {p : Model} {n k j l : ℕ} {r t s a b c R M A C L K : ℝ} {u v w y : X}
variable {g : Chart} {gp : GraphParams p} {fc : FoldChartParams p} {B : Box}
  {α β D Y : ℝ} {f d : ℝ → X} {o : ℝ → ℝ}
variable {hL : 0 < p.L}

lemma boost_Q (r t : ℝ) (u : X) : boost r t (Q u) = Q (boost r t u) := by
  ext j
  simp only [boost_at,Q_apply]
  split <;> simp

lemma boost_lap (hl : lap p u w) (r t : ℝ) :
    lap p (boost r t (Q u)) (boost r t (Q w)) := by
  intro j
  rw [boost_at,boost_at,Q_apply,Q_apply,hl]
  split <;> ring

lemma boost_step (r : ℝ) (hs : s ≤ t + Real.log 2) (u : X) :
    ‖boost r s u‖ ≤ 2*‖boost r t u‖ := by
  rw [show 2*‖boost r t u‖ = ‖(2:ℝ) • boost r t u‖ by rw [norm_smul,Real.norm_of_nonneg (by norm_num)]]
  apply compare_norm
  intro j
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,boost_at,boost_at,abs_mul,abs_mul,abs_mul,
    abs_of_pos (weight_pos _ _ _),abs_of_pos (weight_pos _ _ _),abs_of_pos (by norm_num : (0:ℝ) < 2),
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hi : min (r*j) s ≤ Real.log 2 + min (r*j) t := by
    rw [add_min]
    exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_left
      (Real.log_nonneg (by norm_num)))) ((min_le_right _ _).trans (by linarith))
  simpa only [weight,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)] using Real.exp_le_exp.mpr hi

lemma boost_zero (hr : 0 ≤ r) (u : X) : boost r 0 u = u := by
  ext j
  rw [boost_at,weight,min_eq_right (by positivity),Real.exp_zero,one_mul]

lemma boost_weak (hr : 0 ≤ r) (n : ℕ) (u : X) :
    ‖high n u‖ ≤ Real.exp (-r*n)*‖boost r (r*n) u‖ := by
  rw [show Real.exp (-r*n)*‖boost r (r*n) u‖ = ‖Real.exp (-r*n) • boost r (r*n) u‖ by
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]]
  apply compare_norm
  intro j
  rw [high_mode,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,boost_at,weight]
  split
  · simp only [abs_zero,abs_nonneg]
  · have hnj : n ≤ j := by omega
    rw [min_eq_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hnj) hr),
      ← mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_mul]

end FoldExit.Analytic
