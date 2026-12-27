module

public import Solution.Outgoing.OutgoingTime

public section

/-! # The outgoing time coordinate has no finite lower endpoint -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {a b C x t : ℝ} {f T o : ℝ → ℝ}

lemma log_comparison (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 4 f x)
    (hp : ∀ x ∈ Ioc a b, 0 < f x) (hl : ∀ x ∈ Ioc a b, f x ≤ C*(x-a)) :
    MonotoneOn (fun x => C * flightTime f b x - Real.log (x-a)) (Ioc a b) := by
  have hd (x : ℝ) (hx : x ∈ Ioc a b) : HasDerivAt
      (fun x => C * flightTime f b x - Real.log (x-a)) (C*(f x)⁻¹ - 1/(x-a)) x :=
    ((flightTime_deriv hf hp hx).const_mul C).sub
      (((hasDerivAt_id' x).sub_const a).log (sub_pos.mpr hx.1).ne')
  apply monotoneOn_of_deriv_nonneg (convex_Ioc a b)
    (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => (hd _ (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hy := interior_subset hx
  rw [(hd x hy).deriv,sub_nonneg,← div_eq_mul_inv,div_le_div_iff₀ (sub_pos.mpr hy.1)
    (hp _ hy),one_mul]
  exact hl x hy

lemma time_onto (hab : a < b) (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 4 f x)
    (h₀ : f a = 0) (hp : ∀ x ∈ Ioc a b, 0 < f x) (ht : t ≤ 0) :
    ∃ x ∈ Ioc a b, flightTime f b x = t := by
  obtain ⟨C,hC,hl⟩ := speed_linear hab hf h₀
  have hb := sub_pos.mpr hab
  let z := Real.exp (C*t+Real.log (b-a))
  have hz : 0 < z := Real.exp_pos _
  have hz' : z ≤ b-a := (Real.exp_le_exp.mpr
    (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hC.le ht))).trans_eq (Real.exp_log hb)
  have hz₁ : a+z ∈ Ioc a b := ⟨lt_add_of_pos_right a hz,by linarith only [hz']⟩
  have he : flightTime f b b = 0 := intervalIntegral.integral_same
  have h := log_comparison hf hp hl hz₁ (right_mem_Ioc.mpr hab) hz₁.2
  dsimp only at h
  rw [he,add_sub_cancel_left,show Real.log z = C*t+Real.log (b-a) from Real.log_exp _] at h
  have h₁ : flightTime f b (a+z) ≤ t := by
    apply le_of_mul_le_mul_left _ hC
    linarith only [h]
  have hc : ContinuousOn (flightTime f b) (Icc (a+z) b) :=
    fun y hy => (flightTime_deriv hf hp
      (show y ∈ Ioc a b from ⟨hz₁.1.trans_le hy.1,hy.2⟩)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hz₁.2 hc
    (show t ∈ Icc (flightTime f b (a+z)) (flightTime f b b) from ⟨h₁,ht.trans_eq he.symm⟩)
  exact ⟨x,⟨hz₁.1.trans_le hx.1,hx.2⟩,hx'⟩

end FoldExit.Outgoing
