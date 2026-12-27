module

public import Solution.Inner.Composition

public section

/-! # The multilinear remainder and derivative bounds for products -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {x : E} {f : E → F} {g : F → G} {B C : ℝ}

lemma chain_estimate (hk : 0 < k) (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g (f x))
    (hb : 1 ≤ B) (hc : 0 ≤ C)
    (hi : ∀ j : ℕ, 0 < j → j < k → ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    (ho : ∀ j : ℕ, 1 < j → j ≤ k → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x -
      (fderiv ℝ g (f x)).compContinuousMultilinearMap (iteratedFDeriv ℝ k f x)‖ ≤
      chains k * (C*B^k) := by
  let L := fderiv ℝ g (f x)
  have hl : ContDiffAt ℝ k L (f x) := L.contDiff.contDiffAt
  have hd : DifferentiableAt ℝ g (f x) := hg.differentiableAt (by exact_mod_cast hk.ne')
  have h₁ : fderiv ℝ (g-⇑L) (f x) = 0 := by
    rw [fderiv_sub hd L.differentiableAt,L.fderiv,sub_self]
  have ho' (j : ℕ) (hj : 1 < j) (hjk : j ≤ k) :
      ‖iteratedFDeriv ℝ j (g-⇑L) (f x)‖ ≤ C := by
    have h : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hjk
    rw [iteratedFDeriv_sub_apply (hg.of_le h) (hl.of_le h)]
    exact (norm_sub_le _ _).trans (by rw [clm_higher L hj,add_zero]; exact ho _ hj hjk)
  have hr := chain_tail hk hf (hg.sub hl) h₁ hb hc hi ho'
  change ‖iteratedFDeriv ℝ k (g ∘ f - L ∘ f) x‖ ≤ _ at hr
  rw [iteratedFDeriv_sub_apply (hg.comp x hf) (hl.comp x hf),
    L.iteratedFDeriv_comp_left hf le_rfl] at hr
  exact hr

lemma clm_bound (L : E →L[ℝ] F) (hk : 0 < k) (x : E) :
    ‖iteratedFDeriv ℝ k L x‖ ≤ ‖L‖ := by
  rcases (show 1 ≤ k from hk).eq_or_lt with he|he
  · rw [← he,norm_iteratedFDeriv_one,L.fderiv]
  rw [clm_higher L he]
  exact norm_nonneg _

lemma prod_components {u : E → F × G} (hu : ContDiffAt ℝ k u x) (v : Fin k → E) :
    (iteratedFDeriv ℝ k u x v).1 = iteratedFDeriv ℝ k (fun y => (u y).1) x v ∧
    (iteratedFDeriv ℝ k u x v).2 = iteratedFDeriv ℝ k (fun y => (u y).2) x v := by
  exact ⟨DFunLike.congr_fun
    ((ContinuousLinearMap.fst ℝ F G).iteratedFDeriv_comp_left hu (i := k) le_rfl).symm v,
    DFunLike.congr_fun
    ((ContinuousLinearMap.snd ℝ F G).iteratedFDeriv_comp_left hu (i := k) le_rfl).symm v⟩

end FoldExit.Inner
