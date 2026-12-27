module

public import Solution.Dual.WeakMultiplier

@[expose] public section

/-! # A common multiplier constant from H¹ down to H^{-k-1} -/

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

def cost (p : Model) (k : ℕ) := 1+2*prodCost p k

lemma cost_one (p : Model) (k : ℕ) : 1 ≤ cost p k :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (prodCost_nn _ _))

lemma cost_pos (p : Model) (k : ℕ) : 0 < cost p k := one_pos.trans_le (cost_one _ _)

lemma cost_le (p : Model) (h : j ≤ k) : 2*prodCost p j ≤ cost p k := by
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  unfold prodCost
  gcongr
  norm_num

lemma at_energy (hL : 0 < p.L) (hw : Sob p k w A) (y : X) :
    spatial p 0 (specMul p w y) ≤ cost p k*A*spatial p 0 y := by
  have hs (w : X) := (sob_iff.mp (sob_zero (p:=p) |>.mpr (le_refl ‖w‖))).1
  have h1 : (0:ℝ) ≤ ((↑(0:ℕ):ℝ)+1) := by norm_num
  have hm := ((specMul_bound hL h1 w y (hs w) (hs y)).2 (by norm_num)).1
  have hb := (specMul_zero_le hL w y).2
  have he (i : ℕ) : coef p (specMul p w y) i = cosConv (coef p w) (coef p y) i := by
    rw [coef,specMul,bundle_apply_of_mem hm]
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos_of_pos (q_pos _ _)).ne'
  rw [spatial,ite_eq_left rfl]
  simp_rw [he]
  have hk : 2*Real.sqrt 2*Real.sqrt (∑' i, (q p i)⁻¹) ≤ cost p k := by
    apply le_trans _ (cost_le p (Nat.zero_le _))
    simp only [prodCost,Nat.cast_zero,zero_add,Real.rpow_one]
    have := Real.sqrt_nonneg (∑' i, (q p i)⁻¹)
    exact le_mul_of_one_le_left (by positivity) (by norm_num) |>.trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hk hw.norm (norm_nonneg _) (cost_pos p k).le)
    (by rw [← coefficients_norm]; exact norm_nonneg _))

lemma product_bound (hL : 0 < p.L) (hw : Sob p k w A) (hj : j ≤ k+2) (y : X) :
    ‖lower p j (specMul p w y)‖ ≤ cost p k*A*‖lower p j y‖ := by
  have hc := hw.nn
  match j with
  | 0 =>
    rw [lower_zero,lower_zero]
    refine ((sob_product hL (hw.drop (Nat.zero_le _)) (sob_zero.mpr (le_refl ‖y‖))).norm).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cost_le p (Nat.zero_le _)) hc)
      (norm_nonneg _)
  | 1 =>
    rw [lower_one,lower_one,coefficients_norm,coefficients_norm]
    exact at_energy hL hw y
  | j+2 =>
    have hj' : j ≤ k := by omega
    exact (weak_product hL (hw.drop hj') y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cost_le p hj') hc) (norm_nonneg _))

end FoldExit.Dual
