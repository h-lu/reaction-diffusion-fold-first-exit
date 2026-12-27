module

public import Solution.Inner.SpeedDomain

public section

/-! # A common derivative bound on every projected velocity chart -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {hL : 0 < p.L} {gp : GraphParams p} {n k : ℕ}
    {x y : ℝ × X} {α β B C : ℝ}

lemma GraphInputs_bound (hL : 0 < p.L) (gp : GraphParams p) :
    ∃ M ≥ (1:ℝ), ∀ n, ∀ x ∈ histSet gp, JetBound 4 (graphInputs hL gp n) x M := by
  obtain ⟨M,hM,h⟩ := fluct_regular hL gp
  refine ⟨M,hM,?_⟩
  intro n x hx
  have hf : JetBound 4 (jointFluct hL gp n) x M :=
    ⟨hM,(contDiffAt_graphFluct_five hL gp n x.1 (hist_mem.mp hx)).of_le (by norm_num),h n x hx⟩
  have hid : JetBound 4 (@id (ℝ × X)) x M :=
    JetBound.linear (ContinuousLinearMap.id ℝ (ℝ × X)) hM
      (ContinuousLinearMap.norm_id_le.trans hM)
  have hp : JetBound 4 (Prod.fst : ℝ × X → ℝ) x M :=
    JetBound.linear (ContinuousLinearMap.fst ℝ ℝ X) hM
      (le_trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]; exact le_max_left _ _) hM)
  exact ((hp.pair hf).pair hid).mono (by simp)

theorem speed_regular (hL : 0 < p.L) (gp : GraphParams p) :
    ∃ M ≥ (1:ℝ), ∀ n, ∀ x ∈ domain gp, JetBound 4 (jointSpeed hL gp n) x M := by
  obtain ⟨N,hN,hn⟩ := hist_jets gp
  obtain ⟨M,hM,h⟩ := GraphInputs_bound hL gp
  have hC : 1 ≤ chainCost 4 (1+N) M :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg (chains_nonneg i) (by positivity))
  refine ⟨chainCost 4 (1+N) M + 1,hC.trans (le_add_of_nonneg_right zero_le_one),?_⟩
  intro n x hx
  have hx' := domain_hist hx
  have hg : JetBound 4 (histNonlin p gp n) (graphInputs hL gp n x) (1+N) :=
    ⟨le_add_of_nonneg_right hN,(nonlin_smooth gp n _ hx').of_le (by norm_num),
      fun j _ hj => (hn n _ _ hx' j (hj.trans (by decide))).trans
        (le_add_of_nonneg_left zero_le_one)⟩
  have H := ((hg.comp (h n x hx')).post avgCLM mean_norm).sub
    (JetBound.linear meanSlow le_rfl meanSlow_norm)
  have he := uncut hL n hx
  refine ⟨H.one,H.smooth.congr_of_eventuallyEq he,?_⟩
  intro j hj hj'
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact H.bound _ hj hj'

end FoldExit.Inner
