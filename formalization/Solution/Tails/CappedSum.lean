module

public import Solution.Tails.SpatialTail

@[expose] public section

/-! # A telescoping bound for fourth-order lifts of truncated data -/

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

/-- Sum with the extra four derivatives capped at the N-th frequency. -/
def capped (p : Model) (k N n : ℕ) (w : X) : ℝ :=
  ∑ i ∈ Finset.range n, q p (min i N)^4 * (q p i^k * w i^2)

lemma capped_step (p : Model) (k N n : ℕ) (w : X) :
    capped p k (N+1) n w - capped p k N n w =
      (q p (N+1)^4-q p N^4) * weights p n k (high (N+1) w) := by
  rw [capped,capped,weights,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rcases le_or_gt i N with hi|hi
  · simp [high_mode,min_eq_left hi,min_eq_left (hi.trans N.le_succ),show i < N+1 by omega]
  simp only [high_mode,min_eq_right hi.le,min_eq_right (show N+1 ≤ i by omega),
    ite_eq_right (show ¬(N+1 = 0 ∨ i < N+1) by omega),sub_mul]

lemma step_weight {a b C : ℝ} (hb : 0 < b) :
    (b^4-a^4)*(C/b)^2 ≤ 2*C^2*(b^2-a^2) := by
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (sq_nonneg C) (sq_nonneg (b^2-a^2))]

lemma capped_bound (hw : Sob p k w A)
    (hh : ∀ i > 0, Sob p k (high i w) (C / q p i)) (n N : ℕ) :
    capped p k N n w ≤ A^2 + 2*C^2*(q p N^2-1) := by
  induction N with
  | zero => simpa [capped,weights,q_zero] using hw.finite n
  | succ N ih =>
    have he := mul_le_mul_of_nonneg_left ((hh (N+1) (Nat.succ_pos N)).finite n)
      (sub_nonneg.mpr (pow_le_pow_left₀ (q_pos p N).le (q_mono p N.le_succ) 4))
    rw [← capped_step] at he
    have hs := he.trans (step_weight (q_pos _ _))
    linarith only [ih,hs]

lemma capped_proj (hw : Sob p k w A) (hc : 0 ≤ C)
    (hh : ∀ i > 0, Sob p k (high i w) (C / q p i)) (hN : 0 < N) :
    Sob p (k+4) (proj N w) ((A+2*C)*q p N) := by
  have ha := hw.nn
  have hq := q_pos p N
  refine ⟨by positivity,fun n => ?_⟩
  apply le_trans _ ((capped_bound hw hh n N).trans ?_)
  · apply Finset.sum_le_sum
    intro i _
    rw [proj_apply]
    split
    · rename_i hi
      rw [min_eq_left (show i ≤ N by omega),pow_add]
      ring_nf
      exact le_rfl
    rw [zero_pow (by norm_num : 2 ≠ 0),mul_zero]
    have := q_pos p (min i N)
    have := q_pos p i
    positivity
  rw [mul_pow]
  have hh₁ := one_le_pow₀ (q_ge_one p N) (n:=2)
  calc
    _ ≤ (A^2+2*C^2)*q p N^2 := by nlinarith only [mul_le_mul_of_nonneg_left hh₁ (sq_nonneg A),sq_nonneg C]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

end FoldExit.Tails
