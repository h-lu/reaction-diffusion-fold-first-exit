module

public import Solution.Dual.OperatorCost

@[expose] public section

/-! # Truncation of exponential weights on the Neumann spectrum -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
variable {p : Model} {n k j l : ℕ} {r t s a b c R M A C L K : ℝ} {u v w y : X}

def weight (r t : ℝ) (j : ℕ) := Real.exp (min (r*j) t)

lemma weight_pos (r t : ℝ) (j : ℕ) : 0 < weight r t j := Real.exp_pos _

lemma weight_one (hr : 0 ≤ r) (ht : 0 ≤ t) (j : ℕ) : 1 ≤ weight r t j :=
  Real.one_le_exp_iff.mpr (le_min (by positivity) ht)

lemma weight_triangle (hr : 0 ≤ r) (ht : 0 ≤ t) (hj : j ≤ n+k) :
    weight r t j ≤ weight r t n * weight r t k := by
  rw [weight,weight,weight,← Real.exp_add,Real.exp_le_exp]
  have hb : r*j ≤ r*n+r*k := by
    simpa [mul_add] using mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hj) hr
  have hn : 0 ≤ min (r*n) t := le_min (by positivity) ht
  have hk : 0 ≤ min (r*k) t := le_min (by positivity) ht
  rcases le_total t (r*n) with h|h
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right hk)
  rcases le_total t (r*k) with h'|h'
  · rw [min_eq_right h']
    exact (min_le_right _ _).trans (le_add_of_nonneg_left hn)
  rw [min_eq_left h,min_eq_left h']
  exact (min_le_left _ _).trans hb

def boost (r t : ℝ) : X →L[ℝ] X :=
  diagCLM (weight r t) (Real.exp t) (Real.exp_pos t).le fun j => by
    rw [abs_of_pos (weight_pos _ _ _)]
    exact Real.exp_le_exp.mpr (min_le_right _ _)

lemma boost_at (r t : ℝ) (u : X) (j : ℕ) : boost r t u j = weight r t j * u j :=
  diagCLM_apply _ _ _ _ _ _

lemma compare_norm (h : ∀ j, |u j| ≤ |v j|) : ‖u‖ ≤ ‖v‖ := by
  have hh : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq_tsum,norm_sq_eq_tsum]
    exact (summable_sq u).tsum_le_tsum (fun j => sq_le_sq.mpr (h j)) (summable_sq v)
  exact le_of_sq_le_sq hh (norm_nonneg _)

lemma norm_le_boost (hr : 0 ≤ r) (ht : 0 ≤ t) (u : X) : ‖u‖ ≤ ‖boost r t u‖ := by
  apply compare_norm
  intro j
  rw [boost_at,abs_mul,abs_of_pos (weight_pos _ _ _)]
  exact le_mul_of_one_le_left (abs_nonneg _) (weight_one hr ht _)

def magnitude (u : X) := bundle fun j => |u j|

lemma magnitude_at (u : X) (j : ℕ) : magnitude u j = |u j| := by
  exact bundle_apply_of_mem ((memℓp_two_iff_summable _).mpr (by simpa using summable_sq u)) j

lemma magnitude_norm (u : X) : ‖magnitude u‖ = ‖u‖ :=
  le_antisymm (compare_norm fun j => by simp [magnitude_at])
    (compare_norm fun j => by simp [magnitude_at])

end FoldExit.Analytic
