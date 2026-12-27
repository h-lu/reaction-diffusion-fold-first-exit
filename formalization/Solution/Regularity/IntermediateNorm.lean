module

public import Solution.Regularity.SobolevBound

public section

/-! # Interpolation with a common derivative scale -/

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

lemma power_mid (ha : 0 ≤ A) (hi : i ≤ k) : A^i ≤ 1+A^k := by
  rcases le_total A 1 with h|h
  · exact (pow_le_one₀ ha h).trans (le_add_of_nonneg_right (pow_nonneg ha _))
  exact (pow_le_pow_right₀ h hi).trans (le_add_of_nonneg_left one_pos.le)

lemma relative_weight (ha : 0 ≤ A) (hd : 1 ≤ D) (hi : i ≤ k) (x : ℝ) :
    A^i * x^2 ≤ (D^i)^2 * (x^2 + A^k * x^2 / (D^k)^2) := by
  have hd' := one_pos.trans_le hd
  have he := power_mid (div_nonneg ha (sq_nonneg D)) hi
  rw [div_pow,div_pow,← pow_mul,← pow_mul,mul_comm (2:ℕ) i,mul_comm (2:ℕ) k,
    pow_mul,pow_mul,(div_le_iff₀ (by positivity))] at he
  refine (mul_le_mul_of_nonneg_right he (sq_nonneg x)).trans_eq ?_
  ring

lemma interpolate (hw : ‖w‖ ≤ C) (hh : Sob p k w (C*D^k)) (hd : 1 ≤ D)
    (hi : i ≤ k) : Sob p i w (2*C*D^i) := by
  have hc := (norm_nonneg _).trans hw
  have hd' := one_pos.trans_le hd
  refine ⟨by positivity,fun N => ?_⟩
  have he : weights p N i w ≤ (D^i)^2 *
      ((∑ j ∈ Finset.range N, (w j)^2) + weights p N k w / (D^k)^2) := by
    unfold weights
    rw [Finset.sum_div,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => relative_weight (q_pos p j).le hd hi (w j)
  have h₀ := ((sob_zero (p:=p)).mpr hw).finite N
  simp only [weights,pow_zero,one_mul] at h₀
  have h₁ : weights p N k w / (D^k)^2 ≤ C^2 := by
    rw [div_le_iff₀ (by positivity),← mul_pow]
    exact hh.finite N
  refine he.trans ((mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (sq_nonneg _)).trans ?_)
  linarith only [sq_nonneg (C*D^i)]

lemma coef_weight (p : Model) (N i : ℕ) (w : X) :
    weights p N (1+i) (coef p w) = weights p N i w := by
  apply Finset.sum_congr rfl
  intro j _
  rw [coef,div_pow,Real.sq_sqrt (q_pos _ _).le,pow_add,pow_one]
  have := q_pos p j
  field_simp

lemma projection_weights (hw : ‖w‖ ≤ C) (hh : Sob p k w (C*D^k)) (hd : 1 ≤ D) (N : ℕ) :
    ∀ i ≤ k, weights p N (1+i) (coef p w) ≤ (2*C*D^i)^2 := by
  intro i hi
  rw [coef_weight]
  exact (interpolate hw hh hd hi).finite N

end FoldExit.Regularity
