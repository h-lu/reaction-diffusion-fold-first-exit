module

public import Solution.Regularity.ProjectionJets

public section

/-! # Recovering the inhomogeneous norm from the highest derivative -/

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

lemma q_moment (p : Model) (k j : ℕ) :
    q p j ^ k ≤ 2^k*(1+μ p j ^ k) := by
  rcases le_total (μ p j) 1 with h|h
  · exact (pow_le_pow_left₀ (q_pos p j).le
      (show q p j ≤ 2 by unfold q; linarith only [h]) k).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg (mu_nonneg _ _) _)))
  refine (pow_le_pow_left₀ (q_pos p j).le
    (show q p j ≤ 2*μ p j by unfold q; linarith only [h]) k).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left one_pos.le) (by positivity)

lemma recover_component (hm : Memℓp (analysis p f) 2) (j : ℕ) :
    q p j ^ k * bundle (analysis p f) j ^ 2 =
      q p j ^ (k+1) * component p false f j ^ 2 := by
  rw [bundle_apply_of_mem hm]
  change q p j ^ k * (Real.sqrt (q p j) * _ / p.L) ^ 2 = _
  rw [mul_div_assoc,mul_pow,Real.sq_sqrt (q_pos _ _).le,pow_succ (q p j) k,mul_assoc]
  rfl

lemma square_sum (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 1 ≤ C) (hd : 1 ≤ D) :
    C*(B^2+(A*D^k)^2) ≤ (C*(B+A)*D^k)^2 := by
  have hu : B^2 ≤ (B*D^k)^2 := pow_le_pow_left₀ hB
    (le_mul_of_one_le_right hB (one_le_pow₀ hd)) 2
  have hc := zero_le_one.trans hC
  rw [mul_assoc C (B+A),add_mul,mul_pow C]
  have ht : 0 ≤ (B*D^k)*(A*D^k) := by have := zero_le_one.trans hd; positivity
  exact mul_le_mul (by nlinarith only [hC]) (by nlinarith only [hu,ht]) (by positivity) (sq_nonneg _)

theorem recover_norm (hL : 0 < p.L) (hp : parity p false f) (hm : Memℓp (analysis p f) 2)
    (hf : Differentiable ℝ f) (hb : topBound f B) (h : EnergyJet p k (deriv f) A D) :
    Sob p k (bundle (analysis p f)) (2^(k+1)*(B+A)*D^k) := by
  obtain ⟨hs,he⟩ := derivative_moment hL hp hf h
  obtain ⟨hs',he'⟩ := parseval hL false hf.continuous
  have hB := (abs_nonneg _).trans (hb 0)
  have hA := h.1
  have hd := zero_le_one.trans h.2.1
  refine ⟨by positivity,fun N => ?_⟩
  have h₀ := (hs'.sum_le_tsum (Finset.range N) (fun j _ => sq_nonneg _)).trans
    (he'.trans_le (top_energy hL hf.continuous hb))
  have h₁ := (hs.sum_le_tsum (Finset.range N)
    (fun j _ => mul_nonneg (pow_nonneg (mu_nonneg _ j) _) (sq_nonneg _))).trans he
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (by positivity : 0 ≤ (2:ℝ)^(k+1))).trans
    (square_sum hA hB (one_le_pow₀ (by norm_num)) h.2.1))
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [recover_component hm,← one_add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (q_moment _ _ _) (sq_nonneg _)

end FoldExit.Regularity
