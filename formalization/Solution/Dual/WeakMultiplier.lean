module

public import Solution.Dual.WeakNorm

public section

/-! # Self-adjoint multipliers and frequency separation in the weak norm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Dual
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}

lemma mul_eq (hL : 0 < p.L) (w y : X) : mulX p w y = specMul p w y := by
  apply values_ext hL
  intro x hx
  rw [value_mulX hL _ _ hx,value_specMul hL]

lemma move_product (hL : 0 < p.L) (w u v : X) :
    (∑' j, coef p (specMul p w u) j * coef p v j) =
      ∑' j, coef p u j * coef p (specMul p w v) j := by
  simpa only [proj_zero,mul_eq hL] using mulX_proj_selfAdjoint hL 0 w u v (proj_zero _) (proj_zero _)

lemma weak_product (hL : 0 < p.L) (hw : Sob p k w A) (y : X) :
    weak p k (specMul p w y) ≤ 2*prodCost p k*A*weak p k y := by
  have := hw.nn
  have := prodCost_nn p k
  have := weak_nonneg p k y
  apply weak_test (by positivity)
  intro v C hv
  rw [move_product hL]
  exact (against_sob (sob_product hL hw hv) y).trans_eq (by ring)

lemma project_pair (p : Model) (N : ℕ) (w y : X) :
    (∑' j, coef p (proj N w) j * coef p y j) =
      ∑' j, coef p w j * coef p (proj N y) j := by
  refine tsum_congr fun j => ?_
  simp only [coef,proj_apply]
  split <;> simp

lemma high_pair (p : Model) (N : ℕ) (w y : X) :
    (∑' j, coef p (high N w) j * coef p y j) =
      ∑' j, coef p (high N w) j * coef p (high N y) j := by
  refine tsum_congr fun j => ?_
  simp only [coef,high_mode]
  split <;> simp

lemma weak_low_product (hL : 0 < p.L) (hn : 2 ≤ n)
    (hw : Sob p k w A) (hh : Sob p k (high (n/2) w) K) (y : X) :
    weak p k (proj (n/2) (specMul p w (high n y))) ≤ 2*prodCost p k*K*weak p k (high n y) := by
  have := hh.nn
  have := prodCost_nn p k
  have := weak_nonneg p k (high n y)
  apply weak_test (by positivity)
  intro v C hv
  have hz : Sob p k (high (n/2) (proj (n/2) v)) 0 := by
    rw [high,proj_idem,sub_self]
    exact zero_sob _ _ le_rfl
  have hb := product_tail hL hn hw (sob_proj hv _) hh hz
  rw [mul_zero,add_zero] at hb
  rw [project_pair,move_product hL,high_pair]
  exact (against_sob hb (high n y)).trans_eq (by ring)

lemma heat_split (p : Model) (k n : ℕ) (ht : 0 ≤ t) (w : X) :
    weak p k (heat p t w) ≤ weak p k (proj n w) + Real.exp (-μ p n*t)*weak p k w := by
  have he : heat p t w = heat p t (proj n w) + heat p t (high n w) := by
    simp only [← heatCLM_eq_heat _ _ ht,← map_add,high,add_sub_cancel]
  rw [he]
  refine (weak_add _ _ _ _).trans (add_le_add (weak_heat _ _ ht _) ?_)
  rw [weak,lower_heat _ _ ht,lower_high]
  exact (norm_heat_tail_le p ht n _).trans
    (mul_le_mul_of_nonneg_left (high_norm _ _) (Real.exp_pos _).le)

lemma weak_hot_product (hL : 0 < p.L) (hn : 2 ≤ n) (ht : 0 ≤ t)
    (hw : Sob p k w A) (hh : Sob p k (high (n/2) w) K) (hy : Sob p k (high n y) C) :
    weak p k (heat p t (specMul p w (high n y))) ≤
    2*prodCost p k*(K+Real.exp (-μ p (n/2)*t)*A)*((1/q p n^(k+1))*C) := by
  have ht' := (heat_split p k (n/2) ht (specMul p w (high n y))).trans
    (add_le_add (weak_low_product hL hn hw hh y)
      (mul_le_mul_of_nonneg_left (weak_product hL hw _) (Real.exp_pos _).le))
  have := hw.nn
  have := hh.nn
  have := prodCost_nn p k
  exact ht'.trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left (weak_high hy) (by positivity)))

end FoldExit.Dual
