module

public import Solution.Inner.MixedTerm

public section

/-! # Taylor remainder for a scalar speed with slow displacement -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {S : Set (ℝ × X)} {f : ℝ × X → ℝ} {a b r t C : ℝ} {v w V : X} {k j : ℕ}

lemma mixed_error (hc : Convex ℝ S) (hf : ∀ y ∈ S, JetBound 4 f y C)
    (ha : (a,v) ∈ S) (hr : (a+r,v) ∈ S) (w : X) :
    |fderiv ℝ f (a+r,v) (0,w) - fderiv ℝ f (a,v) (0,w) - r * mixedOp f a v w| ≤
      C*r^2*‖w‖ := by
  have hd := fun y hy => (hf y hy).derivative
  have h := JetBound.linear_error (d := (r,(0:X))) hc hd (by decide) ha (by simpa using hr)
  have he : (r,(0:X)) = r • ((1:ℝ),(0:X)) := by simp
  have h₁ : ‖fderiv ℝ f (a+r,v) - fderiv ℝ f (a,v) -
      r • fderiv ℝ (fderiv ℝ f) (a,v) (1,0)‖ ≤ C*r^2 := by
    rw [he,map_smul] at h
    simpa [Prod.norm_def,norm_smul] using h
  have h₂ := ContinuousLinearMap.le_of_opNorm_le _ h₁ ((0:ℝ),w)
  simpa [mixedOp,Prod.norm_def,Real.norm_eq_abs] using h₂

lemma slow_error (hc : Convex ℝ S) (hf : ∀ y ∈ S, JetBound 4 f y C)
    (ha : (a,v) ∈ S) (hw : (a,v+w) ∈ S) :
    |f (a,v+w) - f (a,v) - fderiv ℝ f (a,v) (0,w)| ≤ C*‖w‖^2 := by
  have h := JetBound.linear_error (d := ((0:ℝ),w)) hc hf (by decide) ha (by simpa using hw)
  simpa [Prod.norm_def,Real.norm_eq_abs] using h

theorem mixed_taylor (hS : IsOpen S) (hc : Convex ℝ S) (hf : ∀ y ∈ S, JetBound 4 f y C)
    (ha : (a,v) ∈ S) (hr : (a+r,v) ∈ S) (hw : (a+r,v+w) ∈ S)
    (h₀ : f (a,v) = 0) (h₁ : deriv (fun t => f (t,v)) a = 0) :
    let k := iteratedDeriv 2 (fun t => f (t,v)) a / 2
    let c := iteratedDeriv 3 (fun t => f (t,v)) a / 6
    let L := fderiv ℝ (fun u => f (a,u)) v
    |f (a+r,v+w) - k*r^2 - c*r^3 - L w - r * mixedOp f a v w| ≤
      C*(r^4+r^2*‖w‖+‖w‖^2) := by
  intro k c L
  have h₁' := cubic_taylor hS hc hf ha hr h₀ h₁
  have h₂ := mixed_error hc hf ha hr w
  have h₃ := slow_error hc hf hr hw
  have he : L w = fderiv ℝ f (a,v) (0,w) := by
    unfold L
    rw [second_partial ((hf _ ha).diff (by decide))]
    rfl
  rw [he]
  change |f (a+r,v) - k*r^2 - c*r^3| ≤ C*r^4 at h₁'
  rw [abs_le] at h₁' h₂ h₃ ⊢
  constructor <;> linarith only [h₁'.1,h₁'.2,h₂.1,h₂.2,h₃.1,h₃.2]

end FoldExit.Inner
