module

public import Solution.Regularity.TameReaction
public import Solution.Incoming.VelSmooth

@[expose] public section

/-! # Bounded finite multipliers for additional spatial derivatives -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Smoothing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}

def multiplier (p : Model) (N k j : ℕ) := if j < N then Real.sqrt (q p j ^ k) else 0

lemma multiplier_bound (p : Model) (N k j : ℕ) :
    |multiplier p N k j| ≤ Real.sqrt (q p N ^ k) := by
  unfold multiplier
  split
  · rename_i h
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (pow_le_pow_left₀ (q_pos p j).le (q_mono p h.le) _)
  rw [abs_zero]
  exact Real.sqrt_nonneg _

def lift (p : Model) (N k : ℕ) : X →L[ℝ] X :=
  diagCLM (multiplier p N k) _ (Real.sqrt_nonneg _) (multiplier_bound p N k)

lemma lift_apply (p : Model) (N k : ℕ) (w : X) (j : ℕ) :
    lift p N k w j = multiplier p N k j * w j := by
  rw [lift,diagCLM_apply]

lemma lift_heat (p : Model) (N k : ℕ) (ht : 0 ≤ t) (w : X) :
    lift p N k (heat p t w) = heat p t (lift p N k w) := by
  ext j
  rw [lift_apply,heat_apply _ _ ht,heat_apply _ _ ht,lift_apply,mul_left_comm]

lemma lift_proj (p : Model) (N k : ℕ) (w : X) (n : ℕ) :
    lift p N k (proj n w) = proj n (lift p N k w) := by
  ext j
  rw [lift_apply,proj_apply,proj_apply,lift_apply]
  split <;> simp

lemma weight_lift (p : Model) (N k i : ℕ) (w : X) :
    weights p N i (lift p N k w) = weights p N (i+k) w := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [lift_apply,multiplier,ite_eq_left (Finset.mem_range.mp hj),mul_pow,
    Real.sq_sqrt (pow_nonneg (q_pos _ _).le _),pow_add,mul_assoc]

lemma lift_norm (p : Model) (N k : ℕ) (w : X) :
    ‖lift p N k w‖^2 = weights p N k w := by
  rw [norm_sq_eq_tsum,tsum_eq_sum (s := Finset.range N)]
  · simpa only [weights,pow_zero,one_mul,zero_add] using weight_lift p N k 0 w
  intro j hj
  simp [lift_apply,multiplier,show ¬ j < N from fun h => hj (Finset.mem_range.mpr h)]

lemma lift_bound (h : Sob p k w C) (N : ℕ) : ‖lift p N k w‖ ≤ C :=
  le_of_sq_le_sq ((lift_norm _ _ _ _).trans_le (h.finite N)) h.nn

lemma of_lift (h : ∀ N, ‖lift p N k w‖ ≤ C) : Sob p k w C := by
  refine ⟨(norm_nonneg _).trans (h 0),fun N => ?_⟩
  rw [← lift_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (h N) 2

lemma of_lift_extra (h : ∀ N, Sob p 1 (lift p N k w) C) : Sob p (k+1) w C := by
  refine ⟨(h 0).nn,fun N => ?_⟩
  rw [Nat.add_comm,← weight_lift]
  exact (h N).finite N

end FoldExit.Smoothing
