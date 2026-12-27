module

public import Solution.Tails.FastDecay

public section

/-! # Early tail bounds in both observation norms -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Tails
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}

lemma high_to_low (h : Sob p k (high N w) C) {A : ℝ} (ha : 0 ≤ A)
    (hy : ∀ j, y j ^ 2 ≤ A^2 * (q p j ^ k * high N w j ^ 2)) : ‖y‖ ≤ A*C := by
  apply le_of_sq_le_sq _ (mul_nonneg ha h.nn)
  rw [norm_sq_eq_tsum,mul_pow]
  refine ((summable_sq _).tsum_le_tsum hy (h.summable.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h.total (sq_nonneg _)

lemma spatial_tail (hh : 1 ≤ p.h) (hj : j ≤ 1) (h : Sob p (p.h-1) (high N w) C) :
    spatial p j (high N w) ≤ tail p N j * C := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rw [← coefficients_norm]
    apply high_to_low h (Estimate.tail_pos _ _ _).le
    intro i
    rw [coefficients_apply,coef,Wave.tail_square,div_pow,Real.sq_sqrt (q_pos _ _).le,
      high_mode]
    split
    · simp
    rename_i hi
    rw [one_div,← div_eq_inv_mul,div_le_div_iff₀ (q_pos _ _) (pow_pos (q_pos _ _) _),
      mul_right_comm (q p i ^ _) _,← pow_succ,Nat.sub_add_cancel hh,mul_comm (q p i ^ _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (q_pos _ _).le
      (q_mono _ (show N ≤ i by omega)) _) (sq_nonneg _)
  change ‖high N w‖ ≤ _
  apply high_to_low h (Estimate.tail_pos _ _ _).le
  intro i
  rw [tail,← Real.rpow_mul_natCast (q_pos p N).le,
    show (((↑(1:ℕ):ℝ)-p.h)/2)*↑(2:ℕ) = -(↑(p.h-1:ℕ):ℝ) by rw [Nat.cast_sub hh]; push_cast; ring,
    Real.rpow_neg (q_pos p N).le,Real.rpow_natCast,le_inv_mul_iff₀ (pow_pos (q_pos _ _) _)]
  rw [high_mode]
  split
  · simp
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (q_pos _ _).le
    (q_mono _ (show N ≤ i by omega)) _) (sq_nonneg _)

end FoldExit.Tails
