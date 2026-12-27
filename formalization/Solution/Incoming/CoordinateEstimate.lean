module

public import Solution.Incoming.SourceDirection

public section

/-! # A one-sided mean value bound tested against finitely many modes -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {s t M : ℝ}

lemma pairing_bound (u v : X) (I : Finset ℕ) :
    |∑ j ∈ I, u j * v j| ≤ ‖u‖ * ‖v‖ := by
  have hs (w : X) : ∑ j ∈ I, w j ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sq_eq_tsum]
    exact (summable_sq w).sum_le_tsum _ fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq I (fun j => u j) (fun j => v j)).trans
    (mul_le_mul (hs u) (hs v) (by positivity) (sq_nonneg _))

lemma coordinate_estimate {f : ℝ → X} (hst : s ≤ t) (hM : 0 ≤ M)
    (hc : ∀ j, ContinuousOn (fun y => f y j) (Icc s t))
    (hd : ∀ y ∈ Ioo s t, ∃ V : X, ‖V‖ ≤ M ∧
      ∀ j, HasDerivWithinAt (fun u => f u j) (V j) (Iic y) y) :
    ‖f t - f s‖ ≤ M*(t-s) := by
  let u := f t - f s
  have hb : ∀ I : Finset ℕ, (∑ j ∈ I, u j ^ 2) ≤ (‖u‖ * M)*(t-s) := by
    intro I
    let g := fun r : ℝ => ∑ j ∈ I, u j * f r j
    have hg : ContinuousOn g (Icc s t) :=
      continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hc j)
    have h₁ : ‖g t-g s‖ ≤ (‖u‖*M)*(t-s) := by
      apply left_estimate hst (by positivity) hg
      intro y hy
      obtain ⟨V,hV,hv⟩ := hd y hy
      refine ⟨∑ j ∈ I, u j * V j,?_,?_⟩
      · exact HasDerivWithinAt.fun_sum (A := fun j r => u j * f r j)
          (fun j _ => (hv j).const_mul (u j))
      rw [Real.norm_eq_abs]
      exact (pairing_bound u V I).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _))
    have he : (∑ j ∈ I, u j ^ 2) = g t-g s := by
      unfold g
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [sq,← mul_sub,u,lp.coeFn_sub,Pi.sub_apply]
    exact he.trans_le ((le_abs_self _).trans h₁)
  have h : ‖u‖^2 ≤ (‖u‖*M)*(t-s) := by
    rw [norm_sq_eq_tsum]
    exact le_of_tendsto (summable_sq u).hasSum (Eventually.of_forall hb)
  rcases (norm_nonneg u).eq_or_lt with hz|hp
  · change ‖u‖ ≤ _
    rw [← hz]
    exact mul_nonneg hM (sub_nonneg.mpr hst)
  rw [sq,mul_assoc] at h
  exact le_of_mul_le_mul_left h hp

end FoldExit.Incoming
