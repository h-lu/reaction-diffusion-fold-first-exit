module

public import Solution.Smoothing.UniformRegularity

@[expose] public section

/-! # Taking a tail at any integer order -/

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

def high (N : ℕ) (w : X) := w - proj N w
def highMap (N : ℕ) : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - projCLM N

lemma high_apply (N : ℕ) (w : X) : highMap N w = high N w := by
  simp [highMap,high,projCLM_eq_proj]

lemma high_mode (N j : ℕ) (w : X) :
    high N w j = if N = 0 ∨ j < N then 0 else w j := by
  simp only [high,lp.coeFn_sub,Pi.sub_apply,proj_apply]
  split <;> simp

lemma high_heat (ht : 0 ≤ t) (p : Model) (N : ℕ) (w : X) :
    high N (heat p t w) = heat p t (high N w) := by
  unfold high
  rw [← heat_proj_comm _ _ ht,← heatCLM_eq_heat _ _ ht,← heatCLM_eq_heat _ _ ht,
    ← heatCLM_eq_heat _ _ ht,map_sub]

lemma high_lift (p : Model) (N n k : ℕ) (w : X) :
    lift p n k (high N w) = high N (lift p n k w) := by
  rw [high,map_sub,lift_proj,high]

lemma high_norm (N : ℕ) (w : X) : ‖high N w‖ ≤ ‖w‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq_eq_tsum,norm_sq_eq_tsum]
  refine (summable_sq _).tsum_le_tsum ?_ (summable_sq _)
  intro j
  rw [high_mode]
  split
  · rw [zero_pow (by norm_num : 2 ≠ 0)]
    exact sq_nonneg _
  exact le_rfl

lemma high_bound (h : Sob p k w C) (N : ℕ) : Sob p k (high N w) C := by
  apply of_lift
  intro n
  rw [high_lift]
  exact (high_norm _ _).trans (lift_bound h n)

lemma gain_tail (h : Sob p (k+2*l) w C) (N : ℕ) :
    Sob p k (high N w) (C/q p N ^ l) := by
  have hq := pow_pos (q_pos p N) l
  refine ⟨div_nonneg h.nn hq.le,fun n => ?_⟩
  rw [div_pow,le_div_iff₀ (by positivity),← pow_mul,mul_comm l]
  refine le_trans ?_ (h.finite n)
  unfold weights
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [high_mode]
  split
  · simp only [zero_pow (by norm_num : 2 ≠ 0),mul_zero,zero_mul]
    exact mul_nonneg (pow_nonneg (q_pos _ _).le _) (sq_nonneg _)
  rename_i hj
  have h₁ := pow_le_pow_left₀ (q_pos p N).le (q_mono p (show N ≤ j by omega)) (2*l)
  rw [pow_add,mul_right_comm (q p j ^ k) (w j ^ 2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (q_pos p j).le k))
    (sq_nonneg _)

lemma high_decay (h : Sob p k (high N w) C) (ht : 0 ≤ t) :
    Sob p k (high N (heat p t w)) (Real.exp (-μ p N*t)*C) := by
  apply of_lift
  intro n
  have hb := lift_bound h n
  rw [high_lift] at hb
  rw [high_lift,lift_heat _ _ _ ht,high_heat ht]
  exact (norm_heat_tail_le p ht N _).trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)

end FoldExit.Tails
