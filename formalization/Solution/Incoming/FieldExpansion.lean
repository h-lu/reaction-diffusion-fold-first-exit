module

public import Solution.Incoming.VelocityModulus

@[expose] public section

/-! # Integrated terminal expansion in the original spatial norm -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {s t T y B M d : ℝ} {q : X} {V : ℝ → X}

def cubicPrimitive (d : ℝ) := (2/3:ℝ) * d^(3/2:ℝ)

lemma cubicPrimitive_zero : cubicPrimitive 0 = 0 := by
  rw [cubicPrimitive,Real.zero_rpow (by norm_num),mul_zero]

lemma cubicPrimitive_deriv (h : y < T) :
    HasDerivAt (fun x => cubicPrimitive (T-x)) (-Real.sqrt (T-y)) y := by
  have hd := ((hasDerivAt_id' y).const_sub T).rpow_const (p := (3/2:ℝ))
    (Or.inl (sub_pos.mpr h).ne')
  refine (hd.const_mul (2/3:ℝ)).congr_deriv ?_
  rw [show (3/2:ℝ) - 1 = 1/2 by norm_num,← Real.sqrt_eq_rpow]
  ring

lemma VelocityArc.primitive (h : VelocityArc p V q s T B M) {b Q : ℝ}
    (hb : 0 < b) (hb' : 2*b ≤ T-s) (hT : T-s ≤ 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hQ : ‖q‖ ≤ Q) (ht : t ∈ Icc s T)
    {u : ℝ → X} (hc : ContinuousOn u (Icc s T))
    (hd : ∀ y ∈ Ioo s T, HasDerivWithinAt u (V y) (Iic y) y) :
    ‖u t-u T+(T-t) • V T - cubicPrimitive (T-t) • q‖ ≤
      (arcCost b B M Q+(M+B))*(T-t)^(7/4:ℝ) := by
  let A := arcCost b B M Q+(M+B)
  let f := fun y => u y - u T + (T-y) • V T - cubicPrimitive (T-y) • q
  have ha : 0 ≤ A :=
    add_nonneg (arcCost_nonneg hb hM ((norm_nonneg _).trans hQ)) (add_nonneg hM hB)
  have hf : ContinuousOn f (Icc t T) := by
    have h₀ : ContinuousOn (fun y : ℝ => T-y) (Icc t T) := continuousOn_const.sub continuousOn_id
    have h₁ : ContinuousOn (fun y => cubicPrimitive (T-y)) (Icc t T) :=
      continuousOn_const.mul (h₀.rpow_const (fun _ _ => Or.inr (by norm_num : (0:ℝ) ≤ 3/2)))
    exact (((hc.mono (Icc_subset_Icc_left ht.1)).sub continuousOn_const).add
      (h₀.smul continuousOn_const)).sub (h₁.smul continuousOn_const)
  have ht₀ := sub_nonneg.mpr ht.2
  have h₁ : ‖f T - f t‖ ≤ A * (T-t)^(3/4:ℝ) * (T-t) := by
    apply left_estimate ht.2 (by positivity) hf
    intro y hy
    have hs := ht.1.trans_lt hy.1
    have hv := hd y ⟨hs,hy.2⟩
    have h₁ := ((hasDerivAt_id' y).const_sub T).smul_const (V T)
    have h₂ := (cubicPrimitive_deriv hy.2).smul_const q
    refine ⟨V y + Real.sqrt (T-y) • q - V T,?_,?_⟩
    · refine (((hv.sub_const (u T)).add h₁.hasDerivWithinAt).sub
        h₂.hasDerivWithinAt).congr_deriv ?_
      simp only [neg_smul,one_smul]
      abel
    have hh := h.terminal hb hb' hT hM hB hQ (d := T-y)
      ⟨sub_pos.mpr hy.2,sub_le_sub_left hs.le _⟩
    rw [sub_sub_cancel] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sub_nonneg.mpr hy.2.le) (sub_le_sub_left hy.1.le _) (by norm_num)) ha)
  have hz : f T = 0 := by simp only [f,sub_self,zero_smul,add_zero,cubicPrimitive_zero]
  rw [hz,zero_sub,norm_neg,mul_assoc] at h₁
  rw [show (7/4:ℝ) = 3/4+1 by norm_num,Real.rpow_add' ht₀ (by norm_num),Real.rpow_one]
  exact h₁

end FoldExit.Incoming
