module

public import Solution.PoleData.PoleFormula

public section

/-! # Lipschitz control for logs with a uniform positive lower bound -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.PoleData
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp FoldExit.CoeffError
open MeasureTheory
variable {q q' : ScalarData} {k μ t s r c m d b A C M K L x y : ℝ}
variable {ι : Type} {s₀ a₁ a₂ b₁ b₂ : ι → ℝ} {Q Q' : ι → ScalarData}

lemma log_bound (hx : 0 < x) (hm : 0 < M) (hmx : M ≤ x) (hb : ‖x‖ ≤ C) :
    ‖Real.log x‖ ≤ C+M⁻¹ := by
  rw [Real.norm_eq_abs]
  have hv := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hv
  have hc := (norm_nonneg _).trans hb
  rw [Real.norm_of_nonneg hx.le] at hb
  exact abs_le.mpr ⟨by linarith only [hv,inv_anti₀ hm hmx,hc],
    by linarith only [hb,Real.log_le_sub_one_of_pos hx,inv_pos.mpr hm]⟩

lemma log_diff (hm : 0 < M) (hx : M ≤ x) (hy : M ≤ y) :
    Real.log x-Real.log y ≤ M⁻¹*‖x-y‖ := by
  have ha := hm.trans_le hx
  have hb := hm.trans_le hy
  rw [← Real.log_div ha.ne' hb.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans ?_
  rw [show x/y-1 = y⁻¹*(x-y) by field_simp]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_pos.mpr hb).le).trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ hm hy) (abs_nonneg _))

lemma logs (ha : positivePair s₀ a₁ a₂) :
    paired s₀ (fun i => Real.log (a₁ i)) (fun i => Real.log (a₂ i)) := by
  obtain ⟨M,hM,hm⟩ := ha.lower
  obtain ⟨C,hC,hb⟩ := ha.bounds
  refine pair_of (by positivity : 0 < C+M⁻¹) (fun i => ⟨
    log_bound (hM.trans_le (hm i).1) hM (hm i).1 (hb i).1,
    log_bound (hM.trans_le (hm i).2) hM (hm i).2 (hb i).2.1⟩)
    (by positivity : 0 < M⁻¹*C) ?_
  intro i
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb i).2.2 (inv_pos.mpr hM).le)
  rw [Real.norm_eq_abs]
  exact abs_sub_le_iff.mpr ⟨log_diff hM (hm i).1 (hm i).2,
    (log_diff hM (hm i).2 (hm i).1).trans_eq (by rw [norm_sub_rev])⟩

lemma cube (ha : positivePair s₀ a₁ a₂) :
    positivePair s₀ (fun i => a₁ i^3) (fun i => a₂ i^3) := by
  simpa only [pow_succ] using ha.square.mul ha

end FoldExit.PoleData
