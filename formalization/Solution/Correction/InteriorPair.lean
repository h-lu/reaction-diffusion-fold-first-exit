module

public import Solution.Correction.InteriorVariation

@[expose] public section

/-! # Comparisons with enough regularity for an unweighted projection error -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
variable {H : Patch h}
variable {P' : ℝ → X}

structure InteriorPair (p : Model) (j : ℕ) (n : ℕ) (u u' : X) (A : ℝ) : Prop where
  left : Sob p (tailOrder p) u A
  right : Sob p (tailOrder p) u' A
  gap : ‖lower p j (u'-u)‖ ≤ A*scale p n

lemma lower_norm_le (p : Model) (j : ℕ) (u : X) : ‖lower p j u‖ ≤ ‖u‖ := by
  simpa only [lower_zero] using lower_antitone p (Nat.zero_le j) u

lemma order_le_tail (p : Model) : order p ≤ tailOrder p := by unfold order tailOrder; omega

lemma InteriorPair.of_bounds (hu : Sob p (tailOrder p) u A) (hu' : Sob p (tailOrder p) u' A)
    (hc : 0 ≤ C) (hg : ‖lower p j (u'-u)‖ ≤ C*scale p n) :
    InteriorPair p j n u u' (A+C) := by
  have hm := le_add_of_nonneg_right (a := A) hc
  exact ⟨hu.mono hm,hu'.mono hm,
    hg.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hu.nn) (scale_pos _ _).le)⟩

lemma InteriorPair.add (hu : InteriorPair p j n u u' A) (hv : InteriorPair p j n v v' C) :
    InteriorPair p j n (u+v) (u'+v') (A+C) := by
  refine ⟨sob_add hu.left hv.left,sob_add hu.right hv.right,?_⟩
  rw [add_sub_add_comm,map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add hu.gap hv.gap)

lemma InteriorPair.sub (hu : InteriorPair p j n u u' A) (hv : InteriorPair p j n v v' C) :
    InteriorPair p j n (u-v) (u'-v') (A+C) := by
  refine ⟨sob_sub hu.left hv.left,sob_sub hu.right hv.right,?_⟩
  rw [sub_sub_sub_comm,map_sub,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hu.gap hv.gap)

lemma InteriorPair.project (hu : InteriorPair p j n u u' A) :
    InteriorPair p j n (proj n (Q u)) (proj 0 (Q u')) (A+A) := by
  have hm := le_add_of_nonneg_right (a := A) hu.left.nn
  refine ⟨(sob_proj (sob_Q hu.left) n).mono hm,(sob_proj (sob_Q hu.right) 0).mono hm,?_⟩
  rw [proj_zero,show Q u' - proj n (Q u) = high n (Q u') + proj n (Q (u'-u)) by
    rw [high,← QCLM_eq_Q (_-_),map_sub,QCLM_eq_Q,QCLM_eq_Q,
      ← projCLM_eq_proj n (_-_),map_sub,projCLM_eq_proj,projCLM_eq_proj]; abel,
      map_add,lower_proj,lower_Q,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((lower_norm_le _ _ _).trans (scaled_tail (sob_Q hu.right) n))
    ((norm_proj_le _ _).trans ((norm_Q_le _).trans hu.gap)))

def pairProductCost (p : Model) (A C : ℝ) := 2*(cost p (tailOrder p)*A*C)

lemma pairProductCost_pos (p : Model) (ha : 0 < A) (hc : 0 < C) :
    0 < pairProductCost p A C := by
  have := cost_pos p (tailOrder p)
  unfold pairProductCost
  positivity

lemma InteriorPair.mul (hu : InteriorPair p j n u u' A) (hv : InteriorPair p j n v v' C)
    (hL : 0 < p.L) (hj : j ≤ order p+2) :
    InteriorPair p j n (specMul p u v) (specMul p u' v') (pairProductCost p A C) := by
  have h₁ := strong_product (Convolution.controls.of_sob hu.left) hL hv.left
  have h₂ := strong_product (Convolution.controls.of_sob hu.right) hL hv.right
  have hm : cost p (tailOrder p)*A*C ≤ pairProductCost p A C :=
    le_mul_of_one_le_left h₁.nn (by norm_num)
  refine ⟨h₁.mono hm,h₂.mono hm,?_⟩
  rw [product_difference hL,product_comm hL (u'-u),map_add]
  have hs := hj.trans (Nat.add_le_add_right (order_le_tail p) 2)
  have hp := (cost_pos p (tailOrder p)).le
  refine (norm_add_le _ _).trans ((add_le_add
    ((product_bound hL hu.right hs _).trans
      (mul_le_mul_of_nonneg_left hv.gap (mul_nonneg hp hu.left.nn)))
    ((product_bound hL hv.left hs _).trans
      (mul_le_mul_of_nonneg_left hu.gap (mul_nonneg hp hv.left.nn)))).trans_eq ?_)
  unfold pairProductCost
  ring

end FoldExit.Correction
