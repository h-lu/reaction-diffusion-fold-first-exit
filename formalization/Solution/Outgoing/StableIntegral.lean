module

public import Solution.Outgoing.StableContinuity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public section

/-! # The integrated terminal response to transverse forcing on a half-line -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {p : Model} {n : ℕ} {A : ℝ → X →L[ℝ] X} {s t T C : ℝ} {u v : X}
    {y z f : ℝ → X}
    {Y : ℝ → ℝ → X}

theorem StableFlow.integral (h : StableFlow p n A)
    (hf : ContinuousOn f (Iic 0)) (hp : ∀ s ≤ 0, proj n (f s) = f s)
    (h₀ : ∀ s ≤ 0, avg (f s) = 0) (hC : ∀ s ≤ 0, ‖f s‖ ≤ C) :
    ∃ Y : ℝ → ℝ → X, (∀ s ≤ 0,
      mild p n 1 s (Icc s 0) (f s) (fun t => A t (Y s t)) (Y s) ∧
      ∀ t ∈ Icc s 0, avg (Y s t) = 0) ∧
      IntegrableOn (fun s => Y s 0) (Iic 0) ∧
      ‖∫ s in Iic (0:ℝ), Y s 0‖ ≤ (μ p 1/2)⁻¹ * C := by
  choose! Y hY using fun s (hs : s ≤ 0) => h.evolve hs (hp s hs)
  have hc := h.terminal_continuous hY h₀ hf
  have h₁ := (integrableOn_exp_mul_Iic (half_pos h.gap) 0).mul_const C
  have hb : ∀ᵐ s ∂volume.restrict (Iic (0:ℝ)), ‖Y s 0‖ ≤ Real.exp (μ p 1/2*s)*C := by
    apply ae_restrict_of_forall_mem measurableSet_Iic
    intro s hs
    have hd := h.decay (h₀ s hs) (hY s hs) (right_mem_Icc.mpr hs)
    rw [zero_sub,neg_mul_neg] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (hC s hs) (Real.exp_pos _).le)
  refine ⟨Y,fun s hs => ⟨hY s hs,fun t ht => h.average (h₀ s hs) (hY s hs) ht⟩,
    h₁.mono' (hc.aestronglyMeasurable measurableSet_Iic) hb,?_⟩
  refine (norm_integral_le_of_norm_le h₁ hb).trans_eq ?_
  rw [integral_mul_const,integral_exp_mul_Iic (half_pos h.gap),mul_zero,Real.exp_zero,one_div]

end FoldExit.Outgoing
