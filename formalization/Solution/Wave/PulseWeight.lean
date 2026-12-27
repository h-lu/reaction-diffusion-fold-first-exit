module

public import Solution.Wave.PulseData

public section

/-! # Comparison with the spectral scale on positive parameter intervals -/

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
variable {A : ℝ}
open FoldExit.Inner

lemma tail_square (p : Model) (n : ℕ) : tail p n 0 ^ 2 = 1 / q p n ^ p.h := by
  rw [tail,← Real.rpow_mul_natCast (q_pos p n).le,
    show (((↑(0:ℕ):ℝ)-p.h)/2)*↑(2:ℕ) = -(p.h:ℝ) by push_cast; ring,
    Real.rpow_neg (q_pos p n).le,Real.rpow_natCast,one_div]

lemma resolution_upper (p : Model) (k d : ℕ) (he : e ≤ 1) :
    resolution p k d e ≤ 2 * (1/q p k ^ (p.h+1)) := by
  have hq := q_pos p k
  rw [resolution,rate,two_mul]
  exact add_le_add
    (one_div_le_one_div_of_le (pow_pos hq _) (pow_le_pow_right₀ (q_ge_one _ _) (by omega)))
    (div_le_div_of_nonneg_right he (pow_pos hq _).le)

lemma pulse_weight (hL : 0 < p.L) (hk : 0 < k) (a : ℝ) (d : ℕ) (he : e ≤ 1) :
    a^2/2 * resolution p k d e ≤ (tail p k 0 * a)^2 / μ p k := by
  refine (mul_le_mul_of_nonneg_left (resolution_upper p k d he)
    (by positivity : 0 ≤ a^2/2)).trans ?_
  rw [mul_pow,tail_square]
  have hq := q_pos p k
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 1/q p k ^ p.h * a^2)
    (mu_pos hL hk) (show μ p k ≤ q p k by unfold q; linarith))
  rw [pow_succ]
  exact le_of_eq (by ring)

lemma mu_large (hL : 0 < p.L) (C : ℝ) : ∃ N > (0:ℕ), ∀ n ≥ N, C ≤ μ p n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (C / μ p 1)
  refine ⟨N+1,Nat.succ_pos _,?_⟩
  intro n hn
  have ht : C / μ p 1 ≤ (n:ℝ) := hN.le.trans (by exact_mod_cast Nat.le_trans (Nat.le_succ N) hn)
  have hs : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.le_trans (Nat.succ_pos N) hn
  refine ((div_le_iff₀ (mu_pos hL one_pos)).mp ht).trans ?_
  rw [show μ p n = (n:ℝ)^2 * μ p 1 by simp only [μ,Nat.cast_one]; ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hs]) (mu_nonneg _ _)

end FoldExit.Wave
