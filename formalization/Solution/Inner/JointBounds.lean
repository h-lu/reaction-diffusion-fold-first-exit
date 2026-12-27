module

public import Solution.Inner.GraphRegular

@[expose] public section

/-! # Uniform bounds for the positive order derivatives of a composition -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {x : E} {f : E → F} {g : F → G} {B C : ℝ}

structure JetBound (k : ℕ) (f : E → F) (x : E) (B : ℝ) : Prop where
  one : 1 ≤ B
  smooth : ContDiffAt ℝ k f x
  bound : ∀ j : ℕ, 0 < j → j ≤ k → ‖iteratedFDeriv ℝ j f x‖ ≤ B

lemma JetBound.nonneg (h : JetBound k f x B) : 0 ≤ B := zero_le_one.trans h.one

lemma JetBound.mono (h : JetBound k f x B) (hBC : B ≤ C) :
    JetBound k f x C :=
  ⟨h.one.trans hBC,h.smooth,fun j hj hj' => (h.bound j hj hj').trans hBC⟩

lemma JetBound.linear (L : E →L[ℝ] F) (hb : 1 ≤ B) (hl : ‖L‖ ≤ B) :
    JetBound k L x B :=
  ⟨hb,L.contDiff.contDiffAt,fun _ hj _ => (clm_bound L hj x).trans hl⟩

lemma JetBound.pair {u : E → G} (hf : JetBound k f x B) (hu : JetBound k u x C) :
    JetBound k (fun y => (f y,u y)) x (max B C) := by
  have h := hf.smooth.prodMk hu.smooth
  refine ⟨hf.one.trans (le_max_left _ _),h,?_⟩
  intro j hj hj'
  have hjk : (j:WithTop ℕ∞) ≤ k := by exact_mod_cast hj'
  refine ContinuousMultilinearMap.opNorm_le_bound (hf.nonneg.trans (le_max_left _ _))
    fun v => ?_
  obtain ⟨h₁,h₂⟩ := prod_components (h.of_le hjk) v
  rw [Prod.norm_def,h₁,h₂]
  exact max_le (((iteratedFDeriv ℝ j f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hf.bound _ hj hj').trans (le_max_left _ _)) (by positivity)))
    (((iteratedFDeriv ℝ j u x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((hu.bound _ hj hj').trans (le_max_right _ _)) (by positivity)))

lemma JetBound.sub {u : E → F} (hf : JetBound k f x B) (hu : JetBound k u x C) :
    JetBound k (f-u) x (B+C) := by
  refine ⟨hf.one.trans (le_add_of_nonneg_right hu.nonneg),hf.smooth.sub hu.smooth,?_⟩
  intro j hj hj'
  have hjk : (j:WithTop ℕ∞) ≤ k := by exact_mod_cast hj'
  rw [iteratedFDeriv_sub_apply (hf.smooth.of_le hjk) (hu.smooth.of_le hjk)]
  exact (norm_sub_le _ _).trans (add_le_add (hf.bound _ hj hj') (hu.bound _ hj hj'))

lemma JetBound.post (hf : JetBound k f x B) (L : F →L[ℝ] G) (hl : ‖L‖ ≤ 1) :
    JetBound k (L ∘ f) x B := by
  refine ⟨hf.one,L.contDiff.contDiffAt.comp x hf.smooth,?_⟩
  intro j hj hj'
  exact (L.norm_iteratedFDeriv_comp_left hf.smooth (by exact_mod_cast hj')).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hl).trans (hf.bound _ hj hj'))

end FoldExit.Inner
