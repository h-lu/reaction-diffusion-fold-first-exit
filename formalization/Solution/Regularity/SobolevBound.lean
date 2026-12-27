module

public import Solution.Regularity.PolynomialBound

@[expose] public section

/-! # Closed spectral norm balls on the fixed space X -/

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

/-- The index counts additional derivatives beyond the single derivative in X. -/
structure Sob (p : Model) (k : ℕ) (w : X) (C : ℝ) : Prop where
  nn : 0 ≤ C
  finite : ∀ N, weights p N k w ≤ C^2

lemma weights_nn (p : Model) (N k : ℕ) (c : ℕ → ℝ) : 0 ≤ weights p N k c :=
  Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg (q_pos p j).le _) (sq_nonneg _)

lemma Sob.summable (h : Sob p k w C) : Summable (fun j => q p j ^ k * w j ^ 2) :=
  summable_of_sum_range_le (fun j => mul_nonneg (pow_nonneg (q_pos p j).le _) (sq_nonneg _)) h.finite

lemma Sob.total (h : Sob p k w C) : (∑' j, q p j ^ k * w j ^ 2) ≤ C^2 :=
  h.summable.tsum_le_of_sum_range_le h.finite

lemma Sob.of_total (hc : 0 ≤ C) (hs : Summable (fun j => q p j ^ k * w j ^ 2))
    (h : (∑' j, q p j ^ k * w j ^ 2) ≤ C^2) : Sob p k w C :=
  ⟨hc,fun N => (hs.sum_le_tsum (Finset.range N)
    (fun j _ => mul_nonneg (pow_nonneg (q_pos p j).le _) (sq_nonneg _))).trans h⟩

lemma sob_zero : Sob p 0 w C ↔ ‖w‖ ≤ C := by
  constructor
  · intro h
    have he := h.total
    simp only [pow_zero,one_mul,← norm_sq_eq_tsum] at he
    exact le_of_sq_le_sq he h.nn
  intro h
  apply Sob.of_total ((norm_nonneg _).trans h)
  · simpa using summable_sq w
  simpa only [pow_zero,one_mul,← norm_sq_eq_tsum] using pow_le_pow_left₀ (norm_nonneg _) h 2

lemma sob_iff :
    Sob p k w C ↔ (Summable fun j => q p j ^ ((k:ℝ)+1-1) * (w j)^2) ∧
      normS p ((k:ℝ)+1) w ≤ C := by
  simp only [normS,add_sub_cancel_right,Real.rpow_natCast,Real.sqrt_le_iff]
  exact ⟨fun h => ⟨h.summable,h.nn,h.total⟩,fun h => Sob.of_total h.2.1 h.1 h.2.2⟩

lemma Sob.mono (h : Sob p k w C) (he : C ≤ M) : Sob p k w M :=
  ⟨h.nn.trans he,fun N => (h.finite N).trans (pow_le_pow_left₀ h.nn he 2)⟩

lemma Sob.drop (h : Sob p k w C) (hi : i ≤ k) : Sob p i w C := by
  refine ⟨h.nn,fun N => le_trans (Finset.sum_le_sum ?_) (h.finite N)⟩
  exact fun j _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (q_ge_one p j) hi) (sq_nonneg _)

lemma Sob.norm (h : Sob p k w C) : ‖w‖ ≤ C := sob_zero.mp (h.drop (Nat.zero_le _))

lemma weights_continuous (p : Model) (N k : ℕ) : Continuous (fun w : X => weights p N k w) := by
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (((lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j).continuous).pow 2)

lemma sob_closed (p : Model) (k : ℕ) (C : ℝ) : IsClosed {w : X | Sob p k w C} := by
  have he : {w : X | Sob p k w C} = {w : X | 0 ≤ C} ∩
      ⋂ N, {w : X | weights p N k w ≤ C^2} := by
    ext w
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
    exact ⟨fun h => ⟨h.nn,h.finite⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [he]
  exact (isClosed_le continuous_const continuous_const).inter
    (isClosed_iInter fun _ => isClosed_le (weights_continuous _ _ _) continuous_const)

end FoldExit.Regularity
