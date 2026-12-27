module

public import Solution.Regularity.DerivativeWeights

@[expose] public section

/-! # Finite trigonometric sums with the normalized Neumann basis -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularity
open FoldExit.Spectral

open MeasureTheory
variable {p : Model} {f g u v : ℝ → ℝ} {w y : X} {D A B C M R K L t s : ℝ}
    {k i j n N : ℕ} {b : Bool}
variable {r : Reaction} {e : ℝ}
variable {c : ℕ → ℝ}

def poly (p : Model) (b : Bool) (N : ℕ) (c : ℕ → ℝ) (x : ℝ) :=
  ∑ j ∈ Finset.range N, c j * basis p b j x

def stepCoef (p : Model) (b : Bool) (c : ℕ → ℝ) (j : ℕ) := c j * freq p b j

lemma poly_deriv (p : Model) (b : Bool) (N : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (poly p b N c) (poly p (!b) N (stepCoef p b c) x) x :=
  HasDerivAt.fun_sum (u := Finset.range N) fun j _ =>
    ((basis_deriv p b j x).const_mul (c j)).congr_deriv (mul_assoc _ _ _).symm

lemma poly_diff (p : Model) (b : Bool) (N : ℕ) (c : ℕ → ℝ) :
    Differentiable ℝ (poly p b N c) := fun x => (poly_deriv p b N c x).differentiableAt

lemma deriv_poly (p : Model) (b : Bool) (N : ℕ) (c : ℕ → ℝ) :
    deriv (poly p b N c) = poly p (!b) N (stepCoef p b c) :=
  funext fun x => (poly_deriv p b N c x).deriv

lemma poly_component (hL : 0 < p.L) (b : Bool) (hj : j < N) (c : ℕ → ℝ) :
    component p b (poly p b N c) j = if b ∧ j = 0 then 0 else c j := by
  unfold component poly
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [intervalIntegral.integral_finsetSum (f := fun i x => c i * (basis p b i x * basis p b j x))
    (fun i _ => (continuous_const.mul ((basis_cont p b i).mul
      (basis_cont p b j))).intervalIntegrable _ _),Finset.sum_div]
  simp_rw [intervalIntegral.integral_const_mul,mul_div_assoc]
  rw [Finset.sum_eq_single j]
  · cases b
    · simp [basis,integral_mode_mul_mode hL]
    simp [basis,integral_sinMode_mul_sinMode hL]
  · intro i _ hi
    cases b
    · simp [basis,integral_mode_mul_mode hL,hi]
    simp [basis,integral_sinMode_mul_sinMode hL,hi]
  exact fun h => (h (Finset.mem_range.mpr hj)).elim

lemma poly_energy (hL : 0 < p.L) (b : Bool) (N : ℕ) (c : ℕ → ℝ) :
    energy p (poly p b N c) ≤ ∑ j ∈ Finset.range N, c j ^ 2 := by
  let F := poly p b N c
  have he : (fun x => F x ^ 2) = fun x => ∑ j ∈ Finset.range N, c j * (F x * basis p b j x) := by
    funext x
    rw [sq]
    conv_lhs => rhs; unfold F poly
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  change (∫ x in -(p.L/2)..p.L/2, F x ^ 2) / p.L ≤ _
  rw [he,intervalIntegral.integral_finsetSum (f := fun j x => c j * (F x * basis p b j x))
    (fun j _ => (continuous_const.mul ((poly_diff p b N c).continuous.mul
      (basis_cont p b j))).intervalIntegrable _ _),Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]
  change c j * component p b (poly p b N c) j ≤ c j ^ 2
  rw [poly_component hL b (Finset.mem_range.mp hj)]
  split
  · rw [mul_zero]; exact sq_nonneg _
  exact (sq _).symm.le

end FoldExit.Regularity
