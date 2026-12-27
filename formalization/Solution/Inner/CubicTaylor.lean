module

public import Solution.Inner.MeanJet

public section

/-! # The fourth-order mean remainder at a double zero -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {S : Set (ℝ × X)} {f : ℝ × X → ℝ} {a b r t C : ℝ} {v w V : X} {k j : ℕ}

lemma cubic_taylor (hS : IsOpen S) (hc : Convex ℝ S) (hf : ∀ y ∈ S, JetBound 4 f y C)
    (ha : (a,v) ∈ S) (hr : (a+r,v) ∈ S)
    (h₀ : f (a,v) = 0) (h₁ : deriv (fun t => f (t,v)) a = 0) :
    let k := iteratedDeriv 2 (fun t => f (t,v)) a / 2
    let c := iteratedDeriv 3 (fun t => f (t,v)) a / 6
    |f (a+r,v) - k*r^2 - c*r^3| ≤ C*r^4 := by
  intro k c
  let g := fun s : ℝ => f ((a,v) + s • (r,(0:X)))
  have h : ContDiffOn ℝ 4 f S := fun _ hy => (hf _ hy).smooth.contDiffWithinAt
  have hz : ContDiffAt ℝ 4 g 0 := line_smooth hf (by simpa using ha)
  have hD (j : ℕ) (hj : j ≤ 4) :
      iteratedDerivWithin j g (Icc 0 1) 0 = r^j * iteratedDeriv j (fun t => f (t,v)) a := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hz.of_le (by exact_mod_cast hj)) (left_mem_Icc.mpr zero_le_one)]
    exact mean_direction hS h ha hj r
  have hg₀ : g 0 = 0 := by simpa [g] using h₀
  have hg₁ : g 1 = f (a+r,v) := by simp [g]
  have he : taylorWithinEval g 3 (Icc 0 1) 0 1 = k*r^2 + c*r^3 := by
    rw [taylorWithinEval_succ _ 2,taylorWithinEval_succ _ 1,taylorWithinEval_succ _ 0,
      taylor_within_zero_eval,hg₀,hD 3 (by decide),hD 2 (by decide),hD 1 (by decide),
      iteratedDeriv_one,h₁]
    norm_num [Nat.factorial,k,c]
    ring
  have h' : ‖g 1 - taylorWithinEval g 3 (Icc 0 1) 0 1‖ ≤ C*r^4 :=
    line_fourth hS hc hf ha hr
  rw [he,hg₁,Real.norm_eq_abs] at h'
  rwa [sub_sub]

end FoldExit.Inner
