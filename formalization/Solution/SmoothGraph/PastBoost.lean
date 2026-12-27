module

public import Solution.SmoothGraph.PastMode

@[expose] public section

/-! # A derivative gained on each active part of a history -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothGraph
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails MeasureTheory
variable {p : Model} {k i j n N l : ℕ} {d s t T C L A K M R e a η : ℝ}
    {w y v : X} {gp : GraphParams p}
open scoped BoundedContinuousFunction

def extra (p : Model) (B : ℝ) := Real.sqrt ((∑' i, (q p i)⁻¹) * B^2)

lemma extra_bound (hL : 0 < p.L) (h : ∀ j, |w j| ≤ C / q p j / Real.sqrt (q p j ^ k)) :
    Sob p (k+1) w (extra p C) := by
  have hs := (summable_inv_q hL).mul_right (C^2)
  refine ⟨Real.sqrt_nonneg _,fun N => ?_⟩
  unfold extra
  rw [Real.sq_sqrt (mul_nonneg (tsum_nonneg fun j => inv_nonneg.mpr (q_pos p j).le)
    (sq_nonneg _)),← tsum_mul_right]
  refine le_trans (Finset.sum_le_sum ?_) (hs.sum_le_tsum (Finset.range N)
    fun i _ => mul_nonneg (inv_nonneg.mpr (q_pos _ _).le) (sq_nonneg _))
  intro j _
  have hq := q_pos p j
  have he := pow_le_pow_left₀ (abs_nonneg _) (h j) 2
  rw [sq_abs,div_pow,div_pow,Real.sq_sqrt (by positivity)] at he
  exact (mul_le_mul_of_nonneg_left he (pow_nonneg hq.le (k+1))).trans_eq (by
    rw [pow_succ]; field_simp)

def modeSize (p : Model) (gp : GraphParams p) (A K : ℝ) :=
  2*gp.R_g + (1 + (μ p 1)⁻¹)*(A+K)

lemma past_boost (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (a : ℝ)
    (hv : ‖v‖ < gp.R_g) (hy : Sob p k v A)
    (hs : ∀ s ≤ 0, Sob p k (cutoffNonlin p gp.R_g n (past p hL gp n a v s,v)) K)
    (ht : t ≤ 0) (hw : ‖past p hL gp n a v t‖ ≤ 2 * gp.R_g) :
    Sob p (k+1) (past p hL gp n a v t) (extra p (modeSize p gp A K)) := by
  have ha := hy.nn
  have hk := (hs t ht).nn
  have hr := gp.hR_pos
  have hμ := mu_pos hL one_pos
  apply extra_bound hL
  intro j
  by_cases hj : j = 0
  · subst j
    rw [q_zero,one_pow,Real.sqrt_one,div_one,div_one]
    have he := coordinate_bound ((sob_zero (p := p)).mpr hw) 0
    rw [pow_zero,Real.sqrt_one,div_one] at he
    exact he.trans (le_add_of_nonneg_right (by positivity))
  have hp := mu_pos hL (Nat.pos_of_ne_zero hj)
  have hq := q_pos p j
  have hh := pow_pos hq k
  rw [past_mode hL gp n a hv hj ht]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (coordinate_bound (sob_proj hy n) j)
      (inv_nonneg.mpr hp.le))
    (backward_integral (K := K / Real.sqrt (q p j ^ k)) hp
      (fun τ hτ => coordinate_bound (hs (t-τ) (by linarith only [ht,hτ])) j))).trans ?_
  rw [← mul_add,← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [le_div_iff₀ hq,q,modeSize]
  calc
    _ = (1 + (μ p j)⁻¹) * (A+K) := by field_simp; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (inv_anti₀ hμ (mu_mono p (Nat.pos_of_ne_zero hj)))) (by positivity)).trans
        (le_add_of_nonneg_left (by positivity))

end FoldExit.SmoothGraph
