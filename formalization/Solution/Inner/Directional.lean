module

public import Solution.Inner.SpeedRegular
public import Mathlib.Analysis.Calculus.Taylor

public section

/-! # Restricting joint derivatives to a segment of either orientation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {x : E} {f : E → F} {g : F → G} {B C : ℝ}

variable {S : Set E} {t : ℝ} {d : E}

lemma lineJet (hS : IsOpen S) (hf : ContDiffOn ℝ k f S) (ht : x+t • d ∈ S)
    {j : ℕ} (hj : j ≤ k) :
    iteratedDeriv j (fun s : ℝ => f (x+s • d)) t =
      iteratedFDeriv ℝ j f (x+t • d) (fun _ => d) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  let g := fun y => f (x+y)
  let T := (fun y => x+y) ⁻¹' S
  have hT : IsOpen T := hS.preimage (continuous_const.add continuous_id)
  have hg : ContDiffOn ℝ k g T :=
    hf.comp (contDiffOn_const.add contDiffOn_id) (fun _ h => h)
  have hU := hT.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hg hT.uniqueDiffOn hU.uniqueDiffOn
    (show L t ∈ T from ht) (i := j) (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen _ hU (show t ∈ L ⁻¹' T from ht),
    iteratedFDerivWithin_of_isOpen _ hT (show L t ∈ T from ht)] at h
  change iteratedFDeriv ℝ j (g ∘ L) t (fun _ => 1) = _
  rw [h,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold g
  rw [iteratedFDeriv_comp_add_left]
  simp only [L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]

lemma along_segment (hc : Convex ℝ S) (hx : x ∈ S) (hd : x+d ∈ S)
    (ht : t ∈ Icc (0:ℝ) 1) : x+t • d ∈ S := by
  apply hc.segment_subset hx hd
  rw [segment_eq_image',add_sub_cancel_left]
  exact mem_image_of_mem _ ht

lemma line_norm (hS : IsOpen S) (hf : ∀ y ∈ S, JetBound k f y C)
    (ht : x+t • d ∈ S) (hk : 0 < k) :
    ‖iteratedDeriv k (fun s : ℝ => f (x+s • d)) t‖ ≤ C*‖d‖^k := by
  have h : ContDiffOn ℝ k f S := fun y hy => (hf _ hy).smooth.contDiffWithinAt
  rw [lineJet hS h ht le_rfl]
  refine ((iteratedFDeriv ℝ k f (x+t • d)).le_opNorm _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right ((hf _ ht).bound _ hk le_rfl) (by positivity)

lemma line_smooth (hf : ∀ y ∈ S, JetBound k f y C) (ht : x+t • d ∈ S) :
    ContDiffAt ℝ k (fun s : ℝ => f (x+s • d)) t :=
  (hf _ ht).smooth.comp (f := fun s => x+s • d) t
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))

end FoldExit.Inner
