module

public import Solution.Analytic.SliceSeries

public section

/-! # Absolute summation in the weighted field norm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
variable {p : Model} {n k j l : ℕ} {r t s a b c R M A C L K : ℝ} {u v w y : X}
variable {P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ}

lemma field_sum {f : ℕ → X} {g : ℕ → ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hg : Summable g) (h : ∀ n, ‖boost r t (f n)‖ ≤ g n) :
    ∃ w, HasSum f w ∧ ‖boost r t w‖ ≤ ∑' n, g n := by
  have hf := hg.of_norm_bounded (fun n => (norm_le_boost hr ht (f n)).trans (h n))
  have hb := hf.hasSum.mapL (boost r t)
  refine ⟨_,hf.hasSum,?_⟩
  rw [← hb.tsum_eq]
  have hh := Summable.of_nonneg_of_le (fun n => norm_nonneg (boost r t (f n))) h hg
  exact (norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_tsum h hg)

lemma field_identify {f : ℕ → X} (hL : 0 < p.L) (hf : HasSum f w)
    (h : ∀ x, HasSum (fun n => value p (f n) x) (r0Slice p (value p u x,value p v x))) :
    rawNonlin p u v = w := by
  have hi : (fun x => r0Slice p (value p u x,value p v x)) = value p w := by
    funext x
    exact (h x).unique (hf.mapL (evalAt p hL x))
  have hp : pointwise p (r0React p) 0 u v = w := by
    funext j
    change analysis p (fun x => r0Slice p (value p u x,value p v x)) j = w j
    rw [hi,analysis_value_eq hL]
  unfold rawNonlin
  rw [hp]
  ext j
  exact bundle_apply_of_mem (lp.memℓp w) j

lemma weighted_value (hL : 0 < p.L) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hu : ‖boost r t u‖ ≤ A) (hv : ‖boost r t v‖ ≤ A) (x : ℝ) :
    ‖(value p u x,value p v x)‖ ≤ embedding p*A := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le ((value_abs_le hL _ _).trans
    (mul_le_mul_of_nonneg_left ((norm_le_boost hr ht u).trans hu) (embedding_nn _)))
    ((value_abs_le hL _ _).trans
    (mul_le_mul_of_nonneg_left ((norm_le_boost hr ht v).trans hv) (embedding_nn _)))

lemma Series.bound (S : Series p P R) (hL : 0 < p.L) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hu : ‖boost r t u‖ ≤ A) (hv : ‖boost r t v‖ ≤ A)
    (hA : embedding p*A < R) (hB : 2*(Dual.cost p 0*A) ≤ R) :
    ‖boost r t (rawNonlin p u v)‖ ≤ (∑' n : ℕ, ‖P (n+2)‖*R^n) * (2*(Dual.cost p 0*A))^2 := by
  choose f hf hb using fun n : ℕ => term_bound P (n+2) hL hr ht hu hv
  let B := 2*(Dual.cost p 0*A)
  have h₀ : 0 ≤ B := by
    have := Dual.cost_pos p 0
    have := (norm_nonneg _).trans hu
    unfold B; positivity
  have hm (n : ℕ) : ‖boost r t (f n)‖ ≤ ‖P (n+2)‖*R^n*B^2 := by
    refine (hb n).trans ?_
    rw [pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h₀ hB n) (norm_nonneg _)) (sq_nonneg _)
  obtain ⟨w,hw,hc⟩ := field_sum hr ht (S.coeff.mul_right (B^2)) hm
  rw [tsum_mul_right] at hc
  suffices rawNonlin p u v = w by rw [this]; exact hc
  apply field_identify hL hw
  intro x
  simp_rw [hf]
  exact S.sum _ ((weighted_value hL hr ht hu hv x).trans_lt hA)

end FoldExit.Analytic
