module

public import Solution.Regularity.Polynomials

@[expose] public section

/-! # Uniform control of all finite spectral approximations -/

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

def embedding (p : Model) := Real.sqrt 2 * Real.sqrt (∑' j, (q p j)⁻¹)

lemma embedding_nn (p : Model) : 0 ≤ embedding p := by unfold embedding; positivity

lemma poly_sup (hL : 0 < p.L) (b : Bool) (N : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    |poly p b N c x| ≤ embedding p * Real.sqrt (∑ j ∈ Finset.range N, q p j * c j ^ 2) := by
  have hb := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N)
    (fun j => (Real.sqrt (q p j))⁻¹) (fun j => Real.sqrt (q p j) * |c j|)
  have hm (j : ℕ) : (Real.sqrt (q p j))⁻¹ * (Real.sqrt (q p j) * |c j|) = |c j| :=
    inv_mul_cancel_left₀ (Real.sqrt_pos_of_pos (q_pos _ _)).ne' _
  simp_rw [hm,inv_pow,mul_pow,sq_abs,Real.sq_sqrt (q_pos p _).le] at hb
  have he := (summable_inv_q hL).sum_le_tsum (Finset.range N)
    (fun j _ => inv_nonneg.mpr (q_pos p j).le)
  rw [embedding,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (basis_bound _ _ _ _) (abs_nonneg _)

def weights (p : Model) (N k : ℕ) (c : ℕ → ℝ) :=
  ∑ j ∈ Finset.range N, q p j ^ k * c j ^ 2

lemma weights_step (p : Model) (b : Bool) (N k : ℕ) (c : ℕ → ℝ) :
    weights p N k (stepCoef p b c) ≤ weights p N (k+1) c := by
  apply Finset.sum_le_sum
  intro j _
  rw [stepCoef,mul_pow,freq_sq,pow_succ (q p j) k,mul_assoc,mul_comm (q p j) ((c j)^2)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by unfold q; linarith : μ p j ≤ q p j) (sq_nonneg _))
    (pow_nonneg (q_pos _ _).le _)

lemma poly_jet {P : (ℝ → ℝ) → ℝ → Prop}
    (h : ∀ b c A, 0 ≤ A → weights p N j c ≤ A^2 → P (poly p b N c) (C*A))
    (hc : 0 ≤ C) (ha : 0 ≤ A) (hd : 1 ≤ D)
    (hw : ∀ i ≤ k, weights p N (j+i) c ≤ (A*D^i)^2) :
    jet P k (poly p b N c) (C*A) D := by
  induction k generalizing b c A with
  | zero =>
    exact jet.zero (mul_nonneg hc ha) hd (poly_diff _ _ _ _).continuous (h b _ A ha (by
      simpa using hw 0 le_rfl))
  | succ k ih =>
    refine jet.step (mul_nonneg hc ha) (poly_diff _ _ _ _) (h b _ A ha (by
      simpa using hw 0 (Nat.zero_le _))) ?_
    rw [deriv_poly,mul_assoc]
    apply ih (mul_nonneg ha (zero_le_one.trans hd))
    intro i hi
    refine (weights_step p b N _ c).trans ?_
    simpa only [Nat.add_assoc,pow_succ' D,mul_assoc] using hw (i+1) (Nat.succ_le_succ hi)

lemma poly_sup_jet (hL : 0 < p.L) (b : Bool) (ha : 0 ≤ A) (hd : 1 ≤ D)
    (hw : ∀ i ≤ k, weights p N (1+i) c ≤ (A*D^i)^2) :
    SupJet k (poly p b N c) (embedding p*A) D := by
  refine poly_jet ?_ (embedding_nn _) ha hd hw
  intro b c A ha h x
  simp only [weights,pow_one] at h
  exact (poly_sup hL b N c x).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨ha,h⟩) (embedding_nn p))

lemma poly_deriv_jet (hL : 0 < p.L) (b : Bool) (ha : 0 ≤ A) (hd : 1 ≤ D)
    (hw : ∀ i ≤ k, weights p N (1+i) c ≤ (A*D^i)^2) :
    EnergyJet p k (deriv (poly p b N c)) A D := by
  rw [deriv_poly,← one_mul A]
  refine poly_jet (j := 0) ?_ zero_le_one ha hd ?_
  · intro a u B _ h
    simp only [weights,pow_zero,one_mul] at h
    rw [one_mul]
    exact (poly_energy hL a N u).trans h
  intro i hi
  exact (weights_step _ _ _ _ _).trans (by simpa [Nat.add_comm] using hw i hi)

end FoldExit.Regularity
