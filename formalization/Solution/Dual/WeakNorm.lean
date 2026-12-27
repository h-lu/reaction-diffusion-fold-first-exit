module

public import Solution.Dual.LowerMap

@[expose] public section

/-! # The negative Sobolev norm and its dual tests -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Dual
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
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}

/-- H^{-(k+1)} expressed on the same X as the physical trajectory. -/
def weak (p : Model) (k : ℕ) (w : X) := ‖lower p (k+2) w‖

lemma weak_nonneg (p : Model) (k : ℕ) (w : X) : 0 ≤ weak p k w := norm_nonneg _

lemma weak_pair (p : Model) (k : ℕ) (w y : X) :
    inner ℝ (lower p (k+2) w) y = ∑' j, coef p w j * coef p (lower p k y) j := by
  rw [L2Inner_eq_inner_invQ,lower_add,lower_two,lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  change y j * lower p k (invQCLM p w) j = lower p k y j * invQCLM p w j
  rw [lower_apply,lower_apply]
  ring

lemma against_sob (h : Sob p k y A) (w : X) :
    |∑' j, coef p w j * coef p y j| ≤ weak p k w * A := by
  obtain ⟨v,hv,rfl⟩ := sob_range h
  rw [← weak_pair]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

lemma weak_of_inner (h : ∀ y : X, |inner ℝ (lower p (k+2) w) y| ≤ A*‖y‖) (ha : 0 ≤ A) :
    weak p k w ≤ A := by
  have hh := h (lower p (k+2) w)
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at hh
  rcases (norm_nonneg (lower p (k+2) w)).eq_or_lt with h₀|hp
  · exact h₀.symm.trans_le ha
  exact le_of_mul_le_mul_right hh hp

lemma weak_test (ha : 0 ≤ A)
    (h : ∀ {y : X} {C : ℝ}, Sob p k y C → |∑' j, coef p w j * coef p y j| ≤ A*C) :
    weak p k w ≤ A := by
  refine weak_of_inner (fun y => ?_) ha
  rw [weak_pair]
  exact h (sob_lower _ _ _)

lemma weak_add (p : Model) (k : ℕ) (w y : X) :
    weak p k (w+y) ≤ weak p k w + weak p k y := by
  simp only [weak,map_add]
  exact norm_add_le _ _

lemma weak_sub (p : Model) (k : ℕ) (w y : X) :
    weak p k (w-y) ≤ weak p k w + weak p k y := by
  simp only [weak,map_sub]
  exact norm_sub_le _ _

lemma weak_heat (p : Model) (k : ℕ) (ht : 0 ≤ t) (w : X) :
    weak p k (heat p t w) ≤ weak p k w := by
  rw [weak,lower_heat _ _ ht]
  exact norm_heat_le _ ht _

lemma weak_proj (p : Model) (k n : ℕ) (w : X) : weak p k (proj n w) ≤ weak p k w := by
  rw [weak,lower_proj]
  exact norm_proj_le _ _

lemma weak_Q (p : Model) (k : ℕ) (w : X) : weak p k (Q w) ≤ weak p k w := by
  rw [weak,lower_Q]
  exact norm_Q_le _

lemma weak_high (h : Sob p k (high n w) A) :
    weak p k (high n w) ≤ (1 / q p n ^ (k+1)) * A := by
  have hp := q_pos p n
  apply high_to_low h (by positivity)
  intro j
  have hq := q_pos p j
  rw [lower_apply,div_pow,Real.sq_sqrt (by positivity),high_mode]
  split
  · simp
  have hn : n ≤ j := by omega
  rw [div_pow,one_pow,one_div,← div_eq_inv_mul,div_le_div_iff₀ (by positivity) (by positivity),
    mul_right_comm (q p j ^ k),← pow_add,mul_comm (q p j ^ _),← pow_mul,
    show k+(k+2) = (k+1)*2 by omega]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (q_mono _ hn) _) (sq_nonneg _)

end FoldExit.Dual
