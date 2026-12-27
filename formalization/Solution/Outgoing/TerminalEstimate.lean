module

public import Solution.Outgoing.TerminalSlope

public section

/-! # Integrating the one-sided comparison against exponential damping -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming MeasureTheory
variable {p : Model} {n : ℕ} {A : ℝ → X →L[ℝ] X} {s t T C l d a b K : ℝ} {u v w : X}
    {y z f g F : ℝ → X} {Y Z : ℝ → ℝ → X}

lemma terminal_integral (hl : l ≤ 0) (ha : 0 < a) (hd : 0 ≤ d)
    (hF : ContinuousOn F (Icc l 0)) (hf : ContinuousOn f (Iic 0))
    (h : ∀ s ∈ Ico l 0, incrementBound F f a d s) :
    ‖F 0 - (∫ t in l..(0:ℝ), f t) - F l‖ ≤ d/a := by
  let g := fun s => ∫ t in l..s, f t
  let B := fun s => Real.exp (a*s)*(d/a)
  have hg : ContinuousOn g (Icc l 0) := by
    have hh : IntegrableOn f (uIcc l 0) volume := by
      rw [uIcc_of_le hl]
      exact (hf.mono Icc_subset_Iic_self).integrableOn_Icc
    simpa only [uIcc_of_le hl] using intervalIntegral.continuousOn_primitive_interval hh
  have hg' : ∀ s ∈ Ico l 0, HasDerivAt g (f s) s := by
    intro s hs
    have hi : IntervalIntegrable f volume l s := (hf.mono (show Icc l s ⊆ Iic (0:ℝ) from
      fun _ hx => hx.2.trans hs.2.le)).intervalIntegrable_of_Icc hs.1
    have hm := (hf.mono Iio_subset_Iic_self).stronglyMeasurableAtFilter (μ := volume)
      isOpen_Iio s hs.2
    exact intervalIntegral.integral_hasDerivAt_right hi hm (hf.continuousAt (Iic_mem_nhds hs.2))
  have hB : ContinuousOn B (Icc l 0) := by unfold B; fun_prop
  have hB' : ∀ s ∈ Ico l 0, HasDerivWithinAt B (Real.exp (a*s)*d) (Ici s) s := by
    intro s _
    apply HasDerivAt.hasDerivWithinAt
    refine ((((hasDerivAt_id' s).const_mul a).exp).mul_const (d/a)).congr_deriv ?_
    field_simp
  have h₁ : ContinuousOn (fun x => ‖F x-g x-F l‖) (Icc l 0) :=
    ((hF.sub hg).sub continuousOn_const).norm
  have h₂ : ‖F l-g l-F l‖ ≤ B l := by
    simp only [g,intervalIntegral.integral_same,sub_zero,sub_self,norm_zero,B]
    positivity
  have h₃ := image_le_of_liminf_slope_right_le_deriv_boundary
    (B' := fun s => Real.exp (a*s)*d) h₁ h₂ hB hB' (fun s hs _ hr =>
      (h _ hs).slope_le (hg' _ hs) (F l) hr) (right_mem_Icc.mpr hl)
  simpa only [g,B,mul_zero,Real.exp_zero,one_mul] using h₃

end FoldExit.Outgoing
