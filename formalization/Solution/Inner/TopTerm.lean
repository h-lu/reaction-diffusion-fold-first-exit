module

public import Solution.Inner.ChainEstimate

public section

/-! # Separating the two input directions of a history nonlinearity -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {x : E} {f : E → F} {g : F → G} {B C : ℝ}

variable {L : ℝ} {D : (F × E) →L[ℝ] G}

lemma direction_norm (hk : 0 < k) (x : E) (v : Fin k → E) :
    ‖iteratedFDeriv ℝ k (@id E) x v‖ ≤ ∏ i, ‖v i‖ := by
  have h := (clm_bound (ContinuousLinearMap.id ℝ E) hk x).trans ContinuousLinearMap.norm_id_le
  exact ((iteratedFDeriv ℝ k id x).le_opNorm v).trans
    (mul_le_of_le_one_left (by positivity) h)

lemma pair_bound (hk : 0 < k) (hf : ContDiffAt ℝ k f x) (hb : 1 ≤ B)
    (h : ‖iteratedFDeriv ℝ k f x‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun y => (f y,y)) x‖ ≤ B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans hb) fun v => ?_
  obtain ⟨h₁,h₂⟩ := prod_components (u := fun y => (f y,y)) (hf.prodMk contDiffAt_id) v
  rw [Prod.norm_def,h₁,h₂]
  exact max_le (((iteratedFDeriv ℝ k f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h (by positivity))) ((direction_norm hk x v).trans
      (le_mul_of_one_le_left (by positivity) hb))

lemma split_direction (hl : ∀ z, ‖D (z,0)‖ ≤ L*‖z‖) (hc : ‖D‖ ≤ C) (q : F × E) :
    ‖D q‖ ≤ L*‖q.1‖ + C*‖q.2‖ := by
  have he : D q = D (q.1,0) + D (0,q.2) := by rw [← map_add]; simp
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (hl _) ((D.le_opNorm _).trans ?_))
  simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

lemma linear_top (hk : 0 < k) (hf : ContDiffAt ℝ k f x)
    (hL : 0 ≤ L) (hl : ∀ z, ‖D (z,0)‖ ≤ L*‖z‖) (hc : ‖D‖ ≤ C) :
    ‖D.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fun y => (f y,y)) x)‖ ≤
      L*‖iteratedFDeriv ℝ k f x‖ + C := by
  have hC := (norm_nonneg _).trans hc
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v =>
    (split_direction hl hc (iteratedFDeriv ℝ k (fun y => (f y,y)) x v)).trans ?_
  obtain ⟨h₁,h₂⟩ := prod_components (u := fun y => (f y,y)) (hf.prodMk contDiffAt_id) v
  rw [h₁,h₂,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ k f x).le_opNorm v) hL)
    (mul_le_mul_of_nonneg_left (direction_norm hk x v) hC)

lemma nonlinear_bound {N : F × E → G} (hk : 0 < k) (hf : ContDiffAt ℝ k f x)
    (hg : ContDiffAt ℝ k N (f x,x)) (hb : 1 ≤ B) (hc : 0 ≤ C)
    (hi : ∀ j : ℕ, 0 < j → j < k → ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    (ho : ∀ j : ℕ, 0 < j → j ≤ k → ‖iteratedFDeriv ℝ j N (f x,x)‖ ≤ C)
    (hL : 0 ≤ L) (hl : ∀ z, ‖fderiv ℝ N (f x,x) (z,0)‖ ≤ L*‖z‖) :
    ‖iteratedFDeriv ℝ k (fun y => N (f y,y)) x‖ ≤
      L*‖iteratedFDeriv ℝ k f x‖ + C + chains k * (C*B^k) := by
  have hd := ho 1 one_pos hk
  rw [norm_iteratedFDeriv_one] at hd
  have h := chain_estimate hk (hf.prodMk contDiffAt_id) hg hb hc
    (fun j hj hj' => pair_bound hj (hf.of_le (by exact_mod_cast hj'.le)) hb (hi _ hj hj'))
    (fun _ hj => ho _ (zero_lt_one.trans hj))
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h (linear_top hk hf hL hl hd))

end FoldExit.Inner
