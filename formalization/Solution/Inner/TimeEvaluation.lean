module

public import Solution.Inner.TopTerm

@[expose] public section

/-! # Evaluation on a weighted history and recovery of a multilinear norm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {x : E} {f : E → F} {g : F → G} {B C : ℝ}

variable {β : ℝ} {w : E → Hist F}

def fieldAt (β : ℝ) (w : E → Hist F) (t : Iic (0:ℝ)) (q : E) :=
  Real.exp (-β*t.val) • w q t

def readAt (β : ℝ) (t : Iic (0:ℝ)) : Hist F →L[ℝ] F :=
  Real.exp (-β*t.val) • BoundedContinuousFunction.evalCLM ℝ t

lemma fieldAt_smooth (hw : ContDiffAt ℝ k w x) (β : ℝ) (t : Iic (0:ℝ)) :
    ContDiffAt ℝ k (fieldAt β w t) x :=
  (readAt (F := F) β t).contDiff.contDiffAt.comp x hw

lemma fieldAt_bound (hw : ContDiffAt ℝ k w x) (β : ℝ) (t : Iic (0:ℝ)) (j : ℕ) (hj : j ≤ k) :
    ‖iteratedFDeriv ℝ j (fieldAt β w t) x‖ ≤
      Real.exp (-β*t.val)*‖iteratedFDeriv ℝ j w x‖ := by
  have hb : ‖readAt (F := F) β t‖ ≤ Real.exp (-β*t.val) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun y => ?_
    change ‖Real.exp (-β*t.val) • y t‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm y t)
      (Real.exp_pos _).le
  have hj' : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hj
  change ‖iteratedFDeriv ℝ j (readAt (F := F) β t ∘ w) x‖ ≤ _
  exact ((readAt (F := F) β t).norm_iteratedFDeriv_comp_left hw hj').trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

lemma history_bound (hw : ContDiffAt ℝ k w x) (hc : 0 ≤ C)
    (h : ∀ t : Iic (0:ℝ), ‖iteratedFDeriv ℝ k (fieldAt β w t) x‖ ≤ Real.exp (-β*t.val)*C) :
    ‖iteratedFDeriv ℝ k w x‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hc fun v =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => ?_
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-β*t.val))
  have h₁ := ((iteratedFDeriv ℝ k (fieldAt β w t) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h t) (by positivity))
  change ‖iteratedFDeriv ℝ k (readAt β t ∘ w) x v‖ ≤ _ at h₁
  rw [(readAt (F := F) β t).iteratedFDeriv_comp_left hw le_rfl,mul_assoc] at h₁
  change ‖Real.exp (-β*t.val) • (iteratedFDeriv ℝ k w x v) t‖ ≤ _ at h₁
  rwa [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at h₁

end FoldExit.Inner
