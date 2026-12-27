module

public import Solution.Incoming.PathSource
public import Mathlib.Analysis.Calculus.Taylor

public section

/-! # Taylor bounds based at the critical mean -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {a b c k d z m C H : ℝ} {f : ℝ → ℝ} {S : ℝ → X}

lemma scalar_taylor (hab : a < b) (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 4 f x)
    (h₀ : f a = 0) (h₁ : deriv f a = 0)
    (hk : iteratedDeriv 2 f a / 2 = k) (hc : iteratedDeriv 3 f a / 6 = c) :
    ∃ C ≥ (0:ℝ), ∀ z ∈ Icc (0:ℝ) (b-a),
      |f (a+z) - k*z^2 - c*z^3| ≤ C*z^4 := by
  have hu := uniqueDiffOn_Icc hab
  have ha := left_mem_Icc.mpr hab.le
  have h₄ := hf a ha
  have h₂ (n : ℕ) (hn : n ≤ 4) : iteratedDerivWithin n f (Icc a b) a = iteratedDeriv n f a :=
    iteratedDerivWithin_eq_iteratedDeriv hu (h₄.of_le (by exact_mod_cast hn)) ha
  obtain ⟨L,h⟩ := exists_taylor_mean_remainder_bound (n := 3)
    (f := f) (a := a) (b := b) (fun x hx => (hf x hx).contDiffWithinAt)
  refine ⟨|L|,abs_nonneg _,?_⟩
  intro z hz
  have h₃ := h (a+z) ⟨le_add_of_nonneg_right hz.1,by linarith only [hz.2]⟩
  have he : taylorWithinEval f 3 (Icc a b) a (a+z) = k*z^2 + c*z^3 := by
    rw [taylorWithinEval_succ _ 2,taylorWithinEval_succ _ 1,taylorWithinEval_succ _ 0,
      taylor_within_zero_eval,h₂ 3 (by decide),h₂ 2 (by decide),h₂ 1 (by decide),
      iteratedDeriv_one,h₀,h₁,← hk,← hc]
    norm_num [Nat.factorial]
    ring
  rw [he,Real.norm_eq_abs,add_sub_cancel_left] at h₃
  rw [sub_sub]
  exact h₃.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hz.1 4))

lemma field_taylor (hab : a < b) (hs : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 S x) :
    ∃ H ≥ (0:ℝ), ∀ z ∈ Icc (0:ℝ) (b-a),
      ‖S (a+z)-S a-z • deriv S a‖ ≤ H*z^2 := by
  have ha := left_mem_Icc.mpr hab.le
  have h₁ := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (n := 1) ((hs a ha).of_le (by norm_num)) ha
  obtain ⟨L,h⟩ := exists_taylor_mean_remainder_bound (n := 1)
    (f := S) (a := a) (b := b) (fun x hx => (hs x hx).contDiffWithinAt)
  refine ⟨|L|,abs_nonneg _,?_⟩
  intro z hz
  have h₂ := h (a+z) ⟨le_add_of_nonneg_right hz.1,by linarith only [hz.2]⟩
  have he : taylorWithinEval S 1 (Icc a b) a (a+z) = S a+z • deriv S a := by
    rw [taylorWithinEval_succ _ 0,taylor_within_zero_eval,h₁,iteratedDeriv_one]
    simp
  rw [he,add_sub_cancel_left] at h₂
  rw [sub_sub]
  exact h₂.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))

end FoldExit.Outgoing
