module

public import Solution.Inner.Directional

public section

/-! # The mean derivatives in the original coordinate -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {S : Set (ℝ × X)} {f : ℝ × X → ℝ} {a b r t C : ℝ} {v w V : X} {k j : ℕ}

lemma mean_derivative (hS : IsOpen S) (hf : ContDiffOn ℝ k f S)
    (ha : (a,v) ∈ S) (hj : j ≤ k) :
    iteratedDeriv j (fun t => f (t,v)) a =
      iteratedFDeriv ℝ j f (a,v) (fun _ => (1,0)) := by
  have he (s : ℝ) : ((0:ℝ),v) + s • ((1:ℝ),(0:X)) = (s,v) := by simp
  have H := lineJet hS hf (x := (0,v)) (t := a) (d := (1,0)) (by rwa [he]) hj
  simpa only [he] using H

lemma mean_bound (hS : IsOpen S) (hf : ∀ y ∈ S, JetBound k f y C)
    (ha : (a,v) ∈ S) (hj : 0 < j) (hj' : j ≤ k) :
    |iteratedDeriv j (fun t => f (t,v)) a| ≤ C := by
  have h : ContDiffOn ℝ k f S := fun _ hy => (hf _ hy).smooth.contDiffWithinAt
  rw [mean_derivative hS h ha hj',← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ j f (a,v)).le_opNorm _).trans ?_
  simpa [Prod.norm_def] using (hf _ ha).bound j hj hj'

lemma mean_direction (hS : IsOpen S) (hf : ContDiffOn ℝ k f S)
    (ha : (a,v) ∈ S) (hj : j ≤ k) (r : ℝ) :
    iteratedDeriv j (fun s : ℝ => f ((a,v) + s • (r,(0:X)))) 0 =
      r^j * iteratedDeriv j (fun t => f (t,v)) a := by
  rw [lineJet hS hf (x := (a,v)) (d := (r,(0:X))) (t := 0) (by simpa) hj,
    zero_smul,add_zero,mean_derivative hS hf ha hj]
  have he := (iteratedFDeriv ℝ j f (a,v)).map_smul_univ
    (fun _ => r) (fun _ => ((1:ℝ),(0:X)))
  simpa using he

lemma line_fourth (hS : IsOpen S) (hc : Convex ℝ S) (hf : ∀ y ∈ S, JetBound 4 f y C)
    (ha : (a,v) ∈ S) (hr : (a+r,v) ∈ S) :
    let g := fun s : ℝ => f ((a,v) + s • (r,(0:X)))
    ‖g 1 - taylorWithinEval g 3 (Icc 0 1) 0 1‖ ≤ C*r^4 := by
  intro g
  have hmem (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : (a,v) + s • (r,(0:X)) ∈ S :=
    along_segment hc ha (by simpa) hs
  have h₁ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 4 g s :=
    line_smooth hf (hmem s hs)
  have h₂ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ‖iteratedDerivWithin 4 g (Icc 0 1) s‖ ≤ C*r^4 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (h₁ s hs) hs]
    have h := line_norm hS hf (hmem s hs) (by decide)
    have he : ‖(r,(0:X))‖^4 = r^4 := by
      simp [Prod.norm_def,Even.pow_abs (by decide : Even 4)]
    rw [he] at h
    exact h
  have h := taylor_mean_remainder_bound (f := g) (n := 3)
    (fun s hs => (h₁ s hs).contDiffWithinAt) (right_mem_Icc.mpr zero_le_one) h₂
  have hh := (hf _ ha).nonneg
  rw [sub_zero,one_pow,mul_one] at h
  exact h.trans (div_le_self (by positivity) (by norm_num [Nat.factorial]))

end FoldExit.Inner
