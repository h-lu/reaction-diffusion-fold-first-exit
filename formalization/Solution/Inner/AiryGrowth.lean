module

public import Solution.Inner.AiryLeft

@[expose] public section

/-! # Uniform bounds for the scalar forcing on the negative half-line -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {k ν₀ c m d b χ K e a s t y : ℝ}

lemma Band.log_left (u : Band k ν₀ c m d b χ K) (ht : 1 ≤ t) :
    |logYFun k ν₀ (-t)| ≤ (4*K+2)*t^2 := by
  have hp := zero_lt_one.trans_le ht
  have ha := (abs_le.mp (logY_error u.fold.1 u.drift.1 hp))
  have hb := Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num : -(3/2:ℝ) ≤ 0)
  have hc : t^(3/2:ℝ) ≤ t^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have hd := mul_le_mul u.root.2 hc (Real.rpow_nonneg hp.le _)
    (by have := u.pos; positivity)
  have hf := (logYFun_neg_bounds u.kpos u.npos hp).2
  have hg := mul_nonneg (Real.sqrt_nonneg (k*ν₀)) (Real.rpow_nonneg hp.le (3/2:ℝ))
  rw [abs_le]
  constructor
  · nlinarith only [ha.1,hb,hd,hg,Real.log_le_sub_one_of_pos hp,ht,
      mul_le_mul_of_nonneg_left ht hp.le]
  linarith only [hf,hg,Real.log_nonneg ht,show 0 ≤ (4*K+2)*t^2 by have := u.pos; positivity]

lemma abs_ratio {x y A : ℝ} (hx : |x| ≤ A) (hy : 1/4 ≤ y) : |x/y| ≤ 4*A := by
  have hp : 0 < y := by linarith
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [hx,mul_le_mul_of_nonneg_left hy ((abs_nonneg _).trans hx)]

def leftCost (K : ℝ) := K*125+5*K+(K+4*(4*K+2)*K)+K

lemma leftCost_pos (h : 0 < K) : 0 < leftCost K := by unfold leftCost; positivity

lemma Band.force_left (u : Band k ν₀ c m d b χ K) (ht : 1 ≤ t) :
    |rFun k ν₀ c m d b χ (-t)| ≤ leftCost K*t^2 := by
  have hp := zero_lt_one.trans_le ht
  have hk := u.pos
  have hw := (u.negative ht).2
  have hs := Real.sqrt_le_self_iff.mpr (Or.inr ht)
  have h₁ : |wFun k ν₀ (-t)|^3 ≤ 125*t^2 := by
    refine (pow_le_pow_left₀ (abs_nonneg _) hw 3).trans ?_
    rw [mul_pow,pow_succ (Real.sqrt t) 2,Real.sq_sqrt hp.le]
    linarith only [mul_le_mul_of_nonneg_left hs hp.le]
  have h₂ := hw.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have h₃ := abs_ratio (u.log_left ht) u.fold.1
  have h₄ := le_mul_of_one_le_right hk.le (one_le_pow₀ ht (n := 2))
  unfold rFun leftCost
  dsimp only
  rw [add_mul,add_mul,add_mul (K*125),add_mul K (4*(4*K+2)*K)]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
      ((abs_sub _ _).trans (add_le_add (u.field.trans h₄) ?_)))) (u.source.trans h₄))
  · rw [abs_mul,abs_pow,mul_assoc]
    exact mul_le_mul u.cubic h₁ (by positivity) hk.le
  · rw [abs_mul,abs_mul,abs_neg,abs_of_pos hp]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hp.le) u.mixed (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  rw [abs_mul]
  exact (mul_le_mul h₃ u.slope (abs_nonneg _) (by positivity)).trans_eq (by ring)

end FoldExit.Inner
