module

public import Solution.Inner.AiryEntry

public section

/-! # A two-sided field estimate at the negative Airy matching time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {p : Model} {n : ℕ} {s t e k ν₀ x M a b c m r h : ℝ} {z : Contact}
    {v V q w : X} {g : Chart}

lemma primitive_match (he : 0 < e) (hM : 0 < M) :
    cubicPrimitive (η e^2*M) = e*cubicPrimitive M := by
  have hp := eta_positive he
  unfold cubicPrimitive
  rw [Real.mul_rpow (sq_nonneg _) hM.le,← Real.rpow_natCast_mul hp.le,
    show ((2:ℕ):ℝ)*(3/2:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast,eta_cube he]
  ring

lemma field_match {d K L : ℝ} {u f : X}
    (hk : 1/4 ≤ k) (hν : 3/8 ≤ ν₀) (he : 0 < e) (hM : 0 < M)
    (hd : d = η e^2*M)
    (hr : ‖f-z.v+d • z.V-cubicPrimitive d • (Real.sqrt (ν₀/k) • q)‖ ≤ K)
    (hu : ‖e⁻¹ • (u-f)-Real.log d • ((4*k)⁻¹ • q)-w‖ ≤ L) :
    ‖u-z.v-trialField k ν₀ e z w q (slowTime z e (-M))‖ ≤
      K + e*(L + 4*M^(-(3/2:ℝ))*‖q‖) := by
  have h₀ : ‖(Real.log d * (4*k)⁻¹ + cubicPrimitive M * Real.sqrt (ν₀/k) -
      airyLog k ν₀ e (-M)) • q‖ ≤ 4*M^(-(3/2:ℝ))*‖q‖ := by
    rw [norm_smul,Real.norm_eq_abs,hd]
    exact mul_le_mul_of_nonneg_right (log_match hk hν he hM) (norm_nonneg _)
  let A := f-z.v+d • z.V-cubicPrimitive d • (Real.sqrt (ν₀/k) • q)
  let B := e⁻¹ • (u-f)-Real.log d • ((4*k)⁻¹ • q)-w
  let C := (Real.log d * (4*k)⁻¹ + cubicPrimitive M * Real.sqrt (ν₀/k) -
      airyLog k ν₀ e (-M)) • q
  have hh : u-z.v-trialField k ν₀ e z w q (slowTime z e (-M)) = A+e • (B+C) := by
    rw [trial_value _ _ _ he,mul_neg,← hd,neg_smul]
    unfold A B C airyField
    rw [show cubicPrimitive d = e*cubicPrimitive M by rw [hd,primitive_match he hM]]
    simp only [sub_smul,add_smul,mul_smul,smul_sub,smul_add,smul_inv_smul₀ he.ne']
    abel
  rw [hh]
  refine (norm_add_le _ _).trans (add_le_add hr ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hu h₀)) he.le

end FoldExit.Inner
