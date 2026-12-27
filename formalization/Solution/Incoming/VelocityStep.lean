module

public import Solution.Incoming.HeatGenerator

@[expose] public section

/-! # Removing a square-root term along the heat propagation -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {s t T y B M d : ℝ} {q : X} {V : ℝ → X}

structure VelocityArc (p : Model) (V : ℝ → X) (q : X) (s T B M : ℝ) : Prop where
  heat_bound : ∀ r, 0 ≤ r → ‖heat p r q - q‖ ≤ Real.sqrt r * B
  size : ∀ r ∈ Icc s T, ‖V r‖ ≤ M
  continuous : ∀ j, ContinuousOn (fun r => V r j) (Icc s T)
  derivative : ∀ y ∈ Ioo s T, ∃ R : X, ‖R‖ ≤ M ∧ ∀ j,
    HasDerivWithinAt (fun r => V r j)
      (-μ p j * V y j + (2*Real.sqrt (T-y))⁻¹*q j + R j) (Iic y) y

def velocityStep (p : Model) (V : ℝ → X) (q : X) (T t y : ℝ) :=
  heat p (t-y) (V y + (Real.sqrt (T-y)-Real.sqrt (T-t)) • q)

lemma velocityStep_apply (p : Model) (V : ℝ → X) (q : X) (T : ℝ) (h : y ≤ t) (j : ℕ) :
    velocityStep p V q T t y j =
      Real.exp (-μ p j*(t-y))*(V y j+(Real.sqrt (T-y)-Real.sqrt (T-t))*q j) := by
  simp only [velocityStep,heat_apply p _ (sub_nonneg.mpr h),lp.coeFn_add,Pi.add_apply,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]

lemma velocityStep_derivative (p : Model) (hy : y < t) (ht : t ≤ T)
    (j : ℕ) {R : X} (h : HasDerivWithinAt (fun r => V r j)
      (-μ p j * V y j + (2*Real.sqrt (T-y))⁻¹*q j + R j) (Iic y) y) :
    HasDerivWithinAt (fun r => velocityStep p V q T t r j)
      ((heat p (t-y) R + (Real.sqrt (T-y)-Real.sqrt (T-t)) • heatGenerator p (t-y) q) j)
        (Iic y) y := by
  have h₁ := (((hasDerivAt_id' y).const_sub t).const_mul (-μ p j)).exp
  have h₂ := ((((hasDerivAt_id' y).const_sub T).sqrt
    (sub_pos.mpr (hy.trans_le ht)).ne').sub_const (Real.sqrt (T-t))).mul_const (q j)
  have h₃ := (h₁.hasDerivWithinAt (s := Iic y)).mul (h.add h₂.hasDerivWithinAt)
  refine (h₃.congr (f₁ := fun r => velocityStep p V q T t r j)
    (fun r hr => velocityStep_apply _ _ _ _ ((show r ≤ y from hr).trans hy.le) _)
    (velocityStep_apply _ _ _ _ hy.le _)).congr_deriv ?_
  simp only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    heat_apply p _ (sub_nonneg.mpr hy.le),heatGenerator_apply p (sub_pos.mpr hy)]
  ring

lemma VelocityArc.step {a : ℝ} (h : VelocityArc p V q s T B M)
    (ha : s ≤ a) (hat : a ≤ t) (ht : t ≤ T) :
    ‖V t - heat p (t-a) (V a + (Real.sqrt (T-a)-Real.sqrt (T-t)) • q)‖ ≤
      (M+B)*(t-a) := by
  have hm := (norm_nonneg _).trans (h.size a ⟨ha,hat.trans ht⟩)
  have hb : 0 ≤ B := by simpa using (norm_nonneg _).trans (h.heat_bound 1 zero_le_one)
  have he : velocityStep p V q T t t = V t := by
    simp only [velocityStep,sub_self,zero_smul,add_zero,heat_zero]
  have hc : ∀ j, ContinuousOn (fun r => velocityStep p V q T t r j) (Icc a t) := by
    intro j
    have hv := (h.continuous j).mono (Icc_subset_Icc ha ht)
    refine ContinuousOn.congr (f := fun y =>
      Real.exp (-μ p j*(t-y))*(V y j+(Real.sqrt (T-y)-Real.sqrt (T-t))*q j)) ?_
      (fun y hy => velocityStep_apply _ _ _ _ hy.2 _)
    have he : ContinuousOn (fun y => Real.exp (-μ p j*(t-y))) (Icc a t) := by fun_prop
    exact he.mul (hv.add (((continuousOn_const.sub continuousOn_id).sqrt.sub continuousOn_const).mul
      continuousOn_const))
  have hd : ∀ y ∈ Ioo a t, ∃ Y : X, ‖Y‖ ≤ M+B ∧ ∀ j,
      HasDerivWithinAt (fun r => velocityStep p V q T t r j) (Y j) (Iic y) y := by
    intro y hy
    obtain ⟨R,hr,hd⟩ := h.derivative y ⟨ha.trans_lt hy.1,hy.2.trans_le ht⟩
    refine ⟨heat p (t-y) R + (Real.sqrt (T-y)-Real.sqrt (T-t)) • heatGenerator p (t-y) q,
      (norm_add_le _ _).trans (add_le_add ((norm_heat_le _ (sub_nonneg.mpr hy.2.le) _).trans hr)
        (weighted_generator hy.2 ht h.heat_bound)),fun j => velocityStep_derivative p hy.2 ht j (hd j)⟩
  have h₁ := coordinate_estimate hat (add_nonneg hm hb) hc hd
  rwa [he] at h₁

end FoldExit.Incoming
