module

public import Solution.Inner.HighestDerivative

@[expose] public section

/-! # Uniform joint graph derivatives through order four -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {hL : 0 < p.L} {gp : GraphParams p} {n k : ℕ}
    {x y : ℝ × X} {α β B C : ℝ}

/-- The order is fixed before the weight, rank and field. -/
lemma history_derivatives (hL : 0 < p.L) (gp : GraphParams p) (hk : k ≤ 5) :
    ∃ M ≥ (1:ℝ), ∀ j : ℕ, 0 < j → j ≤ k → ∀ β ∈ Icc (tier gp j) gp.ηmax,
      ∀ n : ℕ, ∀ x ∈ histSet gp,
        ‖iteratedFDeriv ℝ j (trajectory hL gp n β) x‖ ≤ M := by
  obtain ⟨H,hH,h⟩ := hist_jets gp
  induction k with
  | zero =>
    exact ⟨1,le_rfl,fun j hj h₁ => False.elim ((not_le.mpr hj) h₁)⟩
  | succ k ih =>
    obtain ⟨M,hM,hm⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨max M (newBound gp (k+1) H M),hM.trans (le_max_left _ _),?_⟩
    intro j hj hjk β hβ n x hx
    rcases hjk.eq_or_lt with he|he
    · subst j
      refine (trajectory_bound hL n ⟨Nat.succ_pos _,hk⟩ hx hβ hH h hM ?_).trans
        (le_max_right _ _)
      intro i hi hik
      have hlo : tier gp i ≤ weight gp (k+1) := by
        have ht : Monotone (weight gp) := monotone_nat_of_le_succ
          (fun j => (weight_le gp j).trans (tier_step gp j))
        exact (tier_step gp i).trans (ht hik)
      exact hm _ hi (Nat.le_of_lt_succ hik) _
        ⟨hlo,(weight_le gp _).trans (hβ.1.trans hβ.2)⟩ n x hx
    exact (hm j hj (Nat.le_of_lt_succ he) β hβ n x hx).trans (le_max_left _ _)

def jointFluct (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (x : ℝ × X) :=
  graphFluct p hL gp n x.1 x.2

def jointGraph (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (x : ℝ × X) :=
  graphU p hL gp n x.1 x.2

lemma fluct_regular (hL : 0 < p.L) (gp : GraphParams p) :
    ∃ M ≥ (1:ℝ), ∀ n, ∀ x ∈ histSet gp, ∀ j : ℕ, 0 < j → j ≤ 4 →
      ‖iteratedFDeriv ℝ j (jointFluct hL gp n) x‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := history_derivatives hL gp (by decide : 4 ≤ 5)
  let L := (ContinuousLinearMap.snd ℝ ℝ X).comp (histEval0 (ℝ × X))
  have h₁ : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]
    exact (show ‖(w zeroIic).2‖ ≤ ‖w zeroIic‖ from le_max_right _ _).trans
      (BoundedContinuousFunction.norm_coe_le_norm w zeroIic)
  refine ⟨M,hM,?_⟩
  intro n x hx j hj hj'
  have ht : Monotone (weight gp) := monotone_nat_of_le_succ
    (fun i => (weight_le gp i).trans (tier_step gp i))
  have hu : tier gp j ≤ gp.ηmax :=
    (tier_step gp j).trans ((ht (Nat.succ_le_succ hj')).trans gp.hη_range)
  have hc := trajectory_at hL n (hj'.trans (by decide)) ⟨(weight_le gp j).trans hu,le_rfl⟩ hx
  exact (L.norm_iteratedFDeriv_comp_left hc (n := j) le_rfl).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans
      (hm j hj hj' _ ⟨hu,le_rfl⟩ n x hx))

theorem graph_regular (hL : 0 < p.L) (gp : GraphParams p) :
    ∃ M ≥ (1:ℝ), ∀ n, ∀ x ∈ histSet gp, ∀ j : ℕ, 0 < j → j ≤ 4 →
      ‖iteratedFDeriv ℝ j (jointGraph hL gp n) x‖ ≤ M ∧
      ‖iteratedFDeriv ℝ j (jointFluct hL gp n) x‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := fluct_regular hL gp
  let L := Geometry.flatCLM.comp (ContinuousLinearMap.fst ℝ ℝ X)
  have h₁ : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    change ‖flat q.1‖ ≤ 1*‖q‖
    rw [Spectral.norm_flat,one_mul]
    exact le_max_left _ _
  refine ⟨1+M,le_add_of_nonneg_right (zero_le_one.trans hM),?_⟩
  intro n x hx j hj hj'
  have h := hm n x hx j hj hj'
  have hc : ContDiffAt ℝ j (jointFluct hL gp n) x :=
    (contDiffAt_graphFluct_five hL gp n x.1 (hist_mem.mp hx)).of_le
      (by exact_mod_cast (show j ≤ 5 by omega))
  refine ⟨?_,h.trans (le_add_of_nonneg_left zero_le_one)⟩
  change ‖iteratedFDeriv ℝ j (⇑L + jointFluct hL gp n) x‖ ≤ _
  rw [iteratedFDeriv_add_apply L.contDiff.contDiffAt hc]
  exact (norm_add_le _ _).trans (add_le_add ((clm_bound L hj x).trans h₁) h)

end FoldExit.Inner
