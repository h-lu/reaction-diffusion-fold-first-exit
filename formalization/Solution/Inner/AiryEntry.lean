module

public import Solution.Inner.AiryTrial

public section

/-! # Matching the logarithm and the first field correction without translating the clock -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {p : Model} {n : ℕ} {s t e k ν₀ x M a b c m r h : ℝ} {z : Contact}
    {v V q w : X} {g : Chart}

lemma beta_power (hk : 1/4 ≤ k) (hν : 3/8 ≤ ν₀) :
    1/4 ≤ betaOf k ν₀ ^ (3/2:ℝ) := by
  have h₁ : 0 < k := by linarith
  have h₂ : 0 < ν₀ := by linarith
  have hb := betaOf_pos h₁ h₂
  rw [show (3/2:ℝ)=(3:ℕ)*(1/2:ℝ) by norm_num,Real.rpow_natCast_mul hb.le,
    betaOf_cube h₁ h₂,← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by nlinarith only [hk,hν])

lemma logY_error (hk : 1/4 ≤ k) (hν : 3/8 ≤ ν₀) (hM : 0 < M) :
    |logYFun k ν₀ (-M) + (2/3:ℝ)*Real.sqrt (k*ν₀)*M^(3/2:ℝ) +
      (1/4:ℝ)*Real.log M| ≤ M^(-(3/2:ℝ)) := by
  obtain ⟨h₁,h₂⟩ := logYFun_neg_bounds (by linarith : 0 < k) (by linarith : 0 < ν₀) hM
  rw [abs_of_nonpos h₂,Real.rpow_neg hM.le]
  have hb := beta_power hk hν
  have hp : 0 < betaOf k ν₀ ^ (3/2:ℝ) := by linarith
  apply le_trans (neg_le_neg h₁)
  rw [neg_neg]
  field_simp
  linarith only [hb]

lemma root_ratio (hk : 0 < k) (_hν : 0 < ν₀) :
    Real.sqrt (k*ν₀) = k*Real.sqrt (ν₀/k) := by
  calc
    _ = Real.sqrt (k^2*(ν₀/k)) := by congr 1; field_simp
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg k),Real.sqrt_sq hk.le]

lemma log_match (hk : 1/4 ≤ k) (hν : 3/8 ≤ ν₀) (he : 0 < e) (hM : 0 < M) :
    |Real.log (η e^2*M) * (4*k)⁻¹ + cubicPrimitive M * Real.sqrt (ν₀/k) -
      airyLog k ν₀ e (-M)| ≤ 4 * M^(-(3/2:ℝ)) := by
  have hp := eta_positive he
  have hk' : 0 < k := by linarith only [hk]
  have hν' : 0 < ν₀ := by linarith only [hν]
  have h₀ := logY_error hk hν hM
  let l := logYFun k ν₀ (-M) + (2/3:ℝ)*Real.sqrt (k*ν₀)*M^(3/2:ℝ) + (1/4:ℝ)*Real.log M
  have h₁ : Real.log (η e^2*M) * (4*k)⁻¹ + cubicPrimitive M * Real.sqrt (ν₀/k) -
      airyLog k ν₀ e (-M) = l/k := by
    rw [Real.log_mul (by positivity) hM.ne',Real.log_pow]
    unfold l cubicPrimitive airyLog ell
    rw [one_div,Real.log_inv,root_ratio hk' hν']
    push_cast
    field_simp
    ring
  rw [h₁,abs_div,abs_of_pos hk',div_le_iff₀ hk']
  have hr := mul_le_mul_of_nonneg_left hk (show 0 ≤ M^(-(3/2:ℝ)) by positivity)
  exact h₀.trans (by linarith only [hr])

end FoldExit.Inner
