module

public import Solution.Geometry.Graph
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

/-! # Separating the highest order term in the chain rule -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {x : E} {f : E → F} {g : F → G} {B C : ℝ}

lemma part_lt (c : OrderedFinpartition k) (hc : 1 < c.length) (i : Fin c.length) :
    c.partSize i < k := by
  have hsum : ∑ j, c.partSize j = k := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr c.equivSigma
  have hp : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin]
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
  exact lt_of_lt_of_eq (lt_add_of_pos_right _ (Finset.sum_pos (fun j _ => c.partSize_pos j) hp))
    hsum

lemma clm_higher (L : E →L[ℝ] F) (hk : 1 < k) (x : E) :
    ‖iteratedFDeriv ℝ k L x‖ = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1+1 := ⟨k-2,by omega⟩
  rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv,
    iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]

def chains (k : ℕ) : ℝ := Fintype.card (OrderedFinpartition k)

lemma chains_nonneg (k : ℕ) : 0 ≤ chains k := Nat.cast_nonneg _

lemma chain_tail (hk : 0 < k) (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g (f x))
    (h₁ : fderiv ℝ g (f x) = 0) (hb : 1 ≤ B) (hc : 0 ≤ C)
    (hi : ∀ j : ℕ, 0 < j → j < k → ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    (ho : ∀ j : ℕ, 1 < j → j ≤ k → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ chains k * (C*B^k) := by
  have hb₀ := zero_le_one.trans hb
  rw [iteratedFDeriv_comp hg hf le_rfl]
  unfold FormalMultilinearSeries.taylorComp
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
    (g := fun _ => C*B^k) ?_) (by simp [chains]))
  intro c _
  refine (c.norm_compAlongOrderedFinpartition_le (iteratedFDeriv ℝ c.length g (f x))
    (fun i => iteratedFDeriv ℝ (c.partSize i) f x)).trans ?_
  rcases (show 1 ≤ c.length from c.length_pos hk).eq_or_lt with he|he
  · have hz : ‖iteratedFDeriv ℝ c.length g (f x)‖ = 0 := by
      rw [← he,norm_iteratedFDeriv_one,h₁,norm_zero]
    rw [hz,zero_mul]
    positivity
  refine mul_le_mul (ho _ he c.length_le) ?_ (by positivity) hc
  exact (Finset.prod_le_prod₀ (g := fun _ => B) (fun _ _ => norm_nonneg _)
    (fun i _ => hi _ (c.partSize_pos i) (part_lt c he i))).trans
      (by simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        pow_le_pow_right₀ hb c.length_le)

end FoldExit.Inner
