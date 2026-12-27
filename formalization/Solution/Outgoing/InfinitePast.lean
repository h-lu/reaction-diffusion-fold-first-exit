module

public import Solution.Outgoing.IntegratedFlow

public section

/-! # Control of the omitted tail on the negative half-line -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming MeasureTheory
variable {p : Model} {n : ℕ} {A : ℝ → X →L[ℝ] X} {s t T C l d a b K : ℝ} {u v w : X}
    {y z f g F : ℝ → X} {Y Z : ℝ → ℝ → X}

lemma StableFlow.integrated_tail (H : StableFlow p n A)
    (hf : ∀ s ≤ 0, avg (f s) = 0) (hC : ∀ s ≤ 0, ‖f s‖ ≤ C)
    (hY : ∀ s ≤ 0, Evolves p n A s (f s) (Y s))
    (hi : IntegrableOn (fun t => Y t 0) (Iic 0)) (hl : l ≤ 0) :
    ‖(∫ t in Iic (0:ℝ), Y t 0)-(∫ t in l..(0:ℝ), Y t 0)‖ ≤
      Real.exp (μ p 1/2*l)*(C/(μ p 1/2)) := by
  have he : (∫ t in Iic (0:ℝ), Y t 0) =
      (∫ t in Iic l, Y t 0)+(∫ t in l..(0:ℝ), Y t 0) := by
    rw [intervalIntegral.integral_of_le hl,← setIntegral_union (Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc (hi.mono_set (Iic_subset_Iic.mpr hl)) (hi.mono_set Ioc_subset_Iic_self),
      Iic_union_Ioc_eq_Iic hl]
  rw [he,add_sub_cancel_right]
  have hv := (integrableOn_exp_mul_Iic (half_pos H.gap) l).mul_const C
  refine (norm_integral_le_of_norm_le hv ?_).trans_eq ?_
  · apply ae_restrict_of_forall_mem measurableSet_Iic
    intro s hs
    have hs' := (show s ≤ l from hs).trans hl
    have hd := H.decay (hf s hs') (hY s hs') (right_mem_Icc.mpr hs')
    rw [zero_sub,neg_mul_neg] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (hC s hs') (Real.exp_pos _).le)
  rw [integral_mul_const,integral_exp_mul_Iic (half_pos H.gap)]
  ring

theorem ForcedPath.compare (h : ForcedPath p n A f F l d) (H : StableFlow p n A)
    (hc : ContinuousOn f (Iic 0)) (hf : ∀ s ≤ 0, avg (f s) = 0) (hC : ∀ s ≤ 0, ‖f s‖ ≤ C)
    (hY : ∀ s ≤ 0, Evolves p n A s (f s) (Y s))
    (hi : IntegrableOn (fun t => Y t 0) (Iic 0)) :
    ‖F 0-(∫ t in Iic (0:ℝ), Y t 0)‖ ≤ Real.exp (μ p 1/2*l)*(‖F l‖+C/(μ p 1/2))+d/(μ p 1/2) := by
  have hv := H.integrated_tail hf hC hY hi h.start
  rw [norm_sub_rev] at hv
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ t in l..(0:ℝ), Y t 0) _).trans
    ((add_le_add (h.integral H hc hf hY) hv).trans_eq (by ring))

end FoldExit.Outgoing
