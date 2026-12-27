module

public import Solution.LocalFlow.PairInterval

@[expose] public section

/-! # Lowering by any integer number of derivatives -/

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

def lower (p : Model) (k : ℕ) : X →L[ℝ] X :=
  diagCLM (fun j => (Real.sqrt (q p j ^ k))⁻¹) 1 zero_le_one fun j => by
    have h : 1 ≤ Real.sqrt (q p j ^ k) := Real.one_le_sqrt.mpr (one_le_pow₀ (q_ge_one p j))
    rw [abs_of_pos (inv_pos.mpr (one_pos.trans_le h))]
    exact inv_le_one_of_one_le₀ h

lemma lower_apply (p : Model) (k : ℕ) (w : X) (j : ℕ) :
    lower p k w j = w j / Real.sqrt (q p j ^ k) := by
  rw [lower,diagCLM_apply,inv_mul_eq_div]

lemma lower_zero (p : Model) (w : X) : lower p 0 w = w := by
  ext j
  simp [lower_apply]

lemma lower_add (p : Model) (k i : ℕ) (w : X) : lower p (k+i) w = lower p k (lower p i w) := by
  ext j
  rw [lower_apply,lower_apply,lower_apply,pow_add,Real.sqrt_mul (pow_nonneg (q_pos p j).le _),
    div_div,mul_comm (Real.sqrt _)]

lemma lower_one (p : Model) (w : X) : lower p 1 w = coefficients p w := by
  ext j
  rw [lower_apply,pow_one,coefficients_apply,coef]

lemma lower_two (p : Model) (w : X) : lower p 2 w = invQCLM p w := by
  ext j
  rw [lower_apply,Real.sqrt_sq (q_pos p j).le,invQCLM_apply]

lemma lower_proj (p : Model) (k n : ℕ) (w : X) :
    lower p k (proj n w) = proj n (lower p k w) := by
  ext j
  simp only [lower_apply,proj_apply]
  split <;> simp

lemma lower_high (p : Model) (k n : ℕ) (w : X) :
    lower p k (high n w) = high n (lower p k w) := by
  rw [high,map_sub,lower_proj,high]

lemma lower_Q (p : Model) (k : ℕ) (w : X) : lower p k (Q w) = Q (lower p k w) := by
  ext j
  simp only [lower_apply,Q_apply]
  split <;> simp

lemma lower_heat (p : Model) (k : ℕ) (ht : 0 ≤ t) (w : X) :
    lower p k (heat p t w) = heat p t (lower p k w) := by
  ext j
  rw [lower_apply,heat_apply p t ht,heat_apply p t ht,lower_apply,mul_div_assoc]

lemma sob_lower (p : Model) (k : ℕ) (w : X) : Sob p k (lower p k w) ‖w‖ := by
  refine ⟨norm_nonneg _,fun n => ?_⟩
  rw [norm_sq_eq_tsum]
  refine le_trans (le_of_eq ?_) ((summable_sq w).sum_le_tsum (Finset.range n)
    (fun i _ => sq_nonneg _))
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp := pow_pos (q_pos p j) k
  rw [lower_apply,div_pow,Real.sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne']

lemma sob_range (h : Sob p k w A) : ∃ y : X, ‖y‖ ≤ A ∧ lower p k y = w := by
  let f := fun j => Real.sqrt (q p j ^ k) * w j
  have he (j : ℕ) : f j ^ 2 = q p j ^ k * w j ^ 2 := by
    unfold f
    rw [mul_pow,Real.sq_sqrt (pow_nonneg (q_pos _ _).le _)]
  have hm := (memℓp_two_iff_summable f).mpr (h.summable.congr fun j => (he j).symm)
  refine ⟨bundle f,le_of_sq_le_sq ?_ h.nn,?_⟩
  · rw [norm_sq_eq_tsum]
    exact le_trans (le_of_eq (tsum_congr fun j => by rw [bundle_apply_of_mem hm,he])) h.total
  ext j
  rw [lower_apply,bundle_apply_of_mem hm]
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos_of_pos (pow_pos (q_pos _ _) _)).ne'

end FoldExit.Dual
