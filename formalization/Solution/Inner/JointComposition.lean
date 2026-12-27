module

public import Solution.Inner.JointBounds

@[expose] public section

/-! # An explicit upper bound valid at all lower orders -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {x : E} {f : E → F} {g : F → G} {B C : ℝ}

def chainCost (k : ℕ) (C B : ℝ) := 1 + ∑ j ∈ Finset.range (k+1), chains j * (C*B^j)

lemma JetBound.comp (hg : JetBound k g (f x) C) (hf : JetBound k f x B) :
    JetBound k (g ∘ f) x (chainCost k C B) := by
  have hb := hf.nonneg
  have hc := hg.nonneg
  have hn (j : ℕ) : 0 ≤ chains j * (C*B^j) :=
    mul_nonneg (chains_nonneg _) (by positivity)
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hn _),
    hg.smooth.comp x hf.smooth,?_⟩
  intro j hj hj'
  refine le_trans (b := chains j * (C*B^j)) ?_
    ((Finset.single_le_sum (s := Finset.range (k+1)) (fun i _ => hn i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj'))).trans (le_add_of_nonneg_left zero_le_one))
  rw [iteratedFDeriv_comp hg.smooth hf.smooth (by exact_mod_cast hj')]
  unfold FormalMultilinearSeries.taylorComp
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
    (g := fun _ => C*B^j) ?_) (by simp [chains]))
  intro c _
  refine (c.norm_compAlongOrderedFinpartition_le (iteratedFDeriv ℝ c.length g (f x))
    (fun i => iteratedFDeriv ℝ (c.partSize i) f x)).trans ?_
  refine mul_le_mul (hg.bound _ (c.length_pos hj) (c.length_le.trans hj')) ?_ (by positivity) hc
  exact (Finset.prod_le_prod₀ (g := fun _ => B) (fun _ _ => norm_nonneg _)
    (fun i _ => hf.bound _ (c.partSize_pos i) ((c.partSize_le i).trans hj'))).trans
      (by simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        pow_le_pow_right₀ hf.one c.length_le)

lemma JetBound.derivative {j : ℕ} (h : JetBound (j+1) f x B) :
    JetBound j (fderiv ℝ f) x B := by
  refine ⟨h.one,h.smooth.fderiv_right (by simp),?_⟩
  intro i _ hi
  rw [norm_iteratedFDeriv_fderiv]
  exact h.bound (i+1) (Nat.succ_pos _) (Nat.succ_le_succ hi)

lemma JetBound.first (h : JetBound k f x B) (hk : 1 ≤ k) : ‖fderiv ℝ f x‖ ≤ B := by
  rw [← norm_iteratedFDeriv_one]
  exact h.bound 1 one_pos hk

end FoldExit.Inner
