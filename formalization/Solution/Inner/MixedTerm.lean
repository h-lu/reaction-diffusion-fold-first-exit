module

public import Solution.Inner.LinearTaylor

@[expose] public section

/-! # Identification of the mixed derivative in the frozen scalar equation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {S : Set (ℝ × X)} {f : ℝ × X → ℝ} {a b r t C : ℝ} {v w V : X} {k j : ℕ}

def mixedOp (f : ℝ × X → ℝ) (a : ℝ) (v : X) : X →L[ℝ] ℝ :=
  (fderiv ℝ (fderiv ℝ f) (a,v) (1,0)).comp (ContinuousLinearMap.inr ℝ ℝ X)

lemma second_partial (hf : DifferentiableAt ℝ f (a,v)) :
    fderiv ℝ (fun w => f (a,w)) v =
      (fderiv ℝ f (a,v)).comp (ContinuousLinearMap.inr ℝ ℝ X) :=
  (hf.hasFDerivAt.comp (f := fun w => (a,w)) v
    ((hasFDerivAt_const a v).prodMk (hasFDerivAt_id v))).fderiv

lemma mixed_identity (hf : JetBound 4 f (a,v) C) (V : X) :
    deriv (fun y => fderiv ℝ (fun w => f (y,w)) v V) a = mixedOp f a v V := by
  let ev := ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),V)
  have h₁ := (hf.derivative.diff (by decide)).hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a v))
  have h₂ := ev.hasFDerivAt.comp_hasDerivAt a h₁
  have he : (fun y => fderiv ℝ (fun w => f (y,w)) v V) =ᶠ[𝓝 a]
      (fun y => fderiv ℝ f (y,v) (0,V)) := by
    have hc : ContinuousAt (fun y => (y,v)) a := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually (hf.smooth.eventually (by simp))] with y hy
    rw [second_partial (hy.differentiableAt (by norm_num))]
    rfl
  rw [he.deriv_eq]
  exact h₂.deriv

lemma mixed_norm (hf : JetBound 4 f (a,v) C) : ‖mixedOp f a v‖ ≤ C := by
  have h₁ := jet_apply (v := ((1:ℝ),(0:X))) hf.derivative (by decide)
  have hb : ‖fderiv ℝ (fderiv ℝ f) (a,v) (1,0)‖ ≤ C := by
    simpa [Prod.norm_def] using h₁
  refine ContinuousLinearMap.opNorm_le_bound _ hf.nonneg fun V => ?_
  have h := ContinuousLinearMap.le_of_opNorm_le _ hb ((0:ℝ),V)
  simpa [Prod.norm_def,mixedOp] using h

end FoldExit.Inner
