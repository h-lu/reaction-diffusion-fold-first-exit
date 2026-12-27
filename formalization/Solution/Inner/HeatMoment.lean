module

public import Solution.Incoming.ContactData

@[expose] public section

/-! # Evaluation of a strong Laplacian by moving backwards in slow time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {n : ℕ} {a s t d b R M : ℝ} {v w Z : X} {u f : ℝ → X}

lemma generator_bound (hr : 0 < R)
    (h : ∀ r, 0 ≤ r → ‖heat p r w - w‖ ≤ Real.sqrt r * M) :
    ‖(2*R) • heatGenerator p (R^2) w‖ ≤ 2*M := by
  have he := weighted_generator (y := 0) (t := R^2) (T := R^2) (by positivity) le_rfl h
  rw [sub_self,Real.sqrt_zero,sub_zero,sub_zero,Real.sqrt_sq hr.le] at he
  rw [mul_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

def backwardLap (p : Model) (u : ℝ → X) (Z : X) (t r : ℝ) :=
  if r = 0 then Z else lapHeat p 1 (r^2) (u (t-r^2))

lemma backwardLap_apply (hl : lap p (u t) Z) (j : ℕ) (r : ℝ) :
    backwardLap p u Z t r j = -μ p j * Real.exp (-μ p j * r^2) * u (t-r^2) j := by
  by_cases hr : r = 0
  · simp [backwardLap,hr,hl j]
  rw [backwardLap,ite_eq_right hr,lapHeat_apply (by simpa using sq_pos_of_ne_zero hr),neg_one_mul]

lemma backwardLap_deriv (hl : lap p (u t) Z)
    (hm : mild p n 1 s (Icc s t) v f u) (hc : ContinuousOn f (Icc s t))
    (hr : 0 < R) (hs : s < t-R^2) (j : ℕ) :
    HasDerivAt (fun r => backwardLap p u Z t r j)
      (((2*R) • heatGenerator p (R^2) (f (t-R^2))) j) R := by
  have hd := hasDerivAt_coord_mild hm hc
    (show t-R^2 ∈ Ioo s t from ⟨hs,sub_lt_self t (by positivity)⟩) j
  have hp : HasDerivAt (fun r : ℝ => r^2) (2*R) R :=
    ((hasDerivAt_id' R).pow 2).congr_deriv (by norm_num)
  have he := ((hp.const_mul (-μ p j)).exp).const_mul (-μ p j)
  simp only [backwardLap_apply hl]
  refine (he.mul (hd.comp R (hp.const_sub t))).congr_deriv ?_
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,heatGenerator_apply p
    (show 0 < R^2 by positivity),Function.comp_apply]
  ring

end FoldExit.Inner
