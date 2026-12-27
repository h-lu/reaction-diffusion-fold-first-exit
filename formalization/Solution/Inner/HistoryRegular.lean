module

public import Solution.Inner.WeightBalance

@[expose] public section

/-! # Derivative bounds uniform in the spectral projection -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {x : E} {f : E → F} {g : F → G} {B C : ℝ}

lemma scale_down {m j : ℕ} {S : Set E} (h : ScaleSmoothOn m S f)
    (hj : j ≤ m) : ScaleSmoothOn j S f := by
  induction hj with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

lemma scale_bound {S : Set E} (h : ScaleSmoothOn k S f) :
    ∃ C ≥ (0:ℝ), ∀ j : ℕ, j ≤ k → ∀ y ∈ S, ‖iteratedFDeriv ℝ j f y‖ ≤ C := by
  induction k generalizing F with
  | zero =>
    obtain ⟨M,hM,h₀⟩ := h.of_zero_bound
    refine ⟨M,hM,?_⟩
    intro j hj y hy
    rw [Nat.eq_zero_of_le_zero hj,norm_iteratedFDeriv_zero]
    exact h₀ _ hy
  | succ k ih =>
    obtain ⟨M,hM,h₀⟩ := h.of_zero_bound
    obtain ⟨D,hD,h₁⟩ := ih h.2.2.2.2
    refine ⟨max M D,hM.trans (le_max_left _ _),?_⟩
    intro j hj y hy
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (h₀ _ hy).trans (le_max_left _ _)
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv]
      exact (h₁ j (Nat.le_of_succ_le_succ hj) y hy).trans (le_max_right _ _)

variable {p : Model} {hL : 0 < p.L} {gp : GraphParams p} {n : ℕ}
    {q z : ℝ × X} {α β : ℝ}

def histSet (gp : GraphParams p) : Set (ℝ × X) := univ ×ˢ Metric.ball 0 gp.R_g

lemma hist_open (gp : GraphParams p) : IsOpen (histSet gp) :=
  isOpen_univ.prod Metric.isOpen_ball

lemma hist_mem : q ∈ histSet gp ↔ ‖q.2‖ < gp.R_g := by
  simp [histSet,Metric.mem_ball]

lemma nonlin_smooth (gp : GraphParams p) (n : ℕ) (z : ℝ × X) (hq : q ∈ histSet gp) :
    ContDiffAt ℝ 5 (histNonlin p gp n) (z,q) :=
  ((histNonlin_smooth gp n).1.of_le (by norm_num : (5:WithTop ℕ∞) ≤ ((4+2:ℕ):WithTop ℕ∞))).contDiffAt
    ((isOpen_univ.prod (hist_open gp)).mem_nhds ⟨trivial,hq⟩)

lemma hist_projection (gp : GraphParams p) (n : ℕ) :
    histNonlin p gp n = projCLM n ∘ histNonlin p gp 0 := by
  funext x
  dsimp only [histNonlin,cutoffNonlin,Function.comp_apply]
  rw [proj_zero,map_smul,projCLM_eq_proj]

lemma hist_jets (gp : GraphParams p) :
    ∃ M ≥ (0:ℝ), ∀ n (q z : ℝ × X), q ∈ histSet gp → ∀ j : ℕ, j ≤ 5 →
      ‖iteratedFDeriv ℝ j (histNonlin p gp n) (z,q)‖ ≤ M := by
  obtain ⟨M,hM,h⟩ := scale_bound (histNonlin_smooth gp 0)
  refine ⟨M,hM,?_⟩
  intro n q z hq j hj
  have hp : ‖projCLM n‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul,projCLM_eq_proj]
    exact norm_proj_le n u
  rw [hist_projection gp n]
  exact ((projCLM n).norm_iteratedFDeriv_comp_left (nonlin_smooth gp 0 z hq)
    (by exact_mod_cast hj)).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans
      (h j hj _ ⟨trivial,hq⟩))

end FoldExit.Inner
