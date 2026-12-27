module

public import Solution.Incoming.CoordinateEstimate

public section

/-! # Scalar majorants for paths differentiable in each Fourier mode -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {n : ℕ} {s t a b x D B M : ℝ} {v V w q : X}
    {f g u P : ℝ → X} {c h : ℝ → ℝ}

lemma scalar_majorant (hst : s ≤ t) (hc : ContinuousOn c (Icc s t))
    (hh : ContinuousOn h (Icc s t)) (hd : ∀ y ∈ Ioo s t, ∃ v w,
      HasDerivAt c v y ∧ HasDerivAt h w y ∧ v ≤ w) : c t-c s ≤ h t-h s := by
  have hm : MonotoneOn (fun y => h y-c y) (Icc s t) := by
    have ha : ∀ y ∈ interior (Icc s t),
        ∃ v, HasDerivAt (fun x => h x-c x) v y ∧ 0 ≤ v := by
      rw [interior_Icc]
      intro y hy
      obtain ⟨v,w,h₁,h₂,h₃⟩ := hd y hy
      exact ⟨w-v,h₂.sub h₁,sub_nonneg.mpr h₃⟩
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t) (hh.sub hc)
      (fun y hy => (ha y hy).choose_spec.1.differentiableAt.differentiableWithinAt) ?_
    intro y hy
    obtain ⟨v,h₁,h₂⟩ := ha y hy
    rwa [h₁.deriv]
  linarith only [show h s-c s ≤ h t-c t from hm (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst]

lemma weighted_modes (hst : s ≤ t) (hc : ∀ j, ContinuousOn (fun y => f y j) (Icc s t))
    (hh : ContinuousOn h (Icc s t)) (hd : ∀ y ∈ Ioo s t, ∃ (V : X) (w : ℝ),
      (∀ j, HasDerivAt (fun r => f r j) (V j) y) ∧ HasDerivAt h w y ∧ ‖V‖ ≤ w) :
    ‖f t-f s‖ ≤ h t-h s := by
  let u := f t-f s
  have hb : ∀ I : Finset ℕ, (∑ j ∈ I, u j ^ 2) ≤ ‖u‖*(h t-h s) := by
    intro I
    let g := fun r : ℝ => ∑ j ∈ I, u j * f r j
    have hg : ContinuousOn g (Icc s t) :=
      continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hc j)
    have he : (∑ j ∈ I, u j ^ 2) = g t-g s := by
      unfold g
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [sq,← mul_sub,u,lp.coeFn_sub,Pi.sub_apply]
    rw [he,mul_sub]
    refine scalar_majorant hst hg (continuousOn_const.mul hh) ?_
    intro y hy
    obtain ⟨V,w,hV,hw,hb⟩ := hd y hy
    refine ⟨∑ j ∈ I, u j * V j,‖u‖ * w,?_,hw.const_mul _,?_⟩
    · exact HasDerivAt.fun_sum (A := fun j r => u j * f r j) (fun j _ => (hV j).const_mul (u j))
    exact (le_abs_self _).trans ((pairing_bound u V I).trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
  have hs : ‖u‖^2 ≤ ‖u‖*(h t-h s) := by
    rw [norm_sq_eq_tsum]
    exact le_of_tendsto (summable_sq u).hasSum (Eventually.of_forall hb)
  rcases (norm_nonneg u).eq_or_lt with hz|hp
  · have hh' : (0:ℝ)-0 ≤ h t-h s := by
      refine scalar_majorant (c := fun _ => 0) hst continuousOn_const hh ?_
      intro y hy
      obtain ⟨V,w,_,hw,hb⟩ := hd y hy
      exact ⟨0,w,hasDerivAt_const _ _,hw,(norm_nonneg _).trans hb⟩
    rw [sub_zero] at hh'
    exact hz.symm.trans_le hh'
  rw [sq] at hs
  exact le_of_mul_le_mul_left hs hp

end FoldExit.Inner
