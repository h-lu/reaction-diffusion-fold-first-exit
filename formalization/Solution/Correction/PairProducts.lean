module

public import Solution.Correction.PairEstimate

@[expose] public section

/-! # Products and elliptic inversion for two ranks -/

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

def productCost (p : Model) (A C : ℝ) := cost p (order p)*A*C+cost p (order p)*A*C

lemma productCost_pos (p : Model) (ha : 0 < A) (hc : 0 < C) : 0 < productCost p A C := by
  have := cost_pos p (order p)
  unfold productCost
  positivity

lemma rough_mul (hL : 0 < p.L) (hu : Smooth p ε u u' A) (hv : Rough p ε v v' C) :
    Rough p ε (specMul p u v) (specMul p u' v') (productCost p A C) := by
  have hs := shifted_product hL hu.left hv.left
  have ht := le_add_of_nonneg_right (a := cost p (order p)*A*C) hs.nn
  refine ⟨hs.mono ht,(shifted_product hL hu.right hv.right).mono ht,?_⟩
  rw [← map_sub,← lower_add]
  have hp := (cost_pos p (order p)).le
  exact (mixed_difference hL hu.right hv.left).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (rough_gap hv) (mul_nonneg hp hu.left.nn))
      (mul_le_mul_of_nonneg_left hu.gap (mul_nonneg hp hv.left.nn))).trans_eq
        (by unfold productCost; ring))

lemma weak_mul (hL : 0 < p.L) (hu : Smooth p ε u u' A) (hv : Weak p ε v v' C) :
    Weak p ε (specMul p u v) (specMul p u' v') (productCost p A C) := by
  have hs := strong_product (Convolution.controls.of_sob hu.left) hL hv.left
  have ht := le_add_of_nonneg_right (a := cost p (order p)*A*C) hs.nn
  exact ⟨hs.mono ht,(strong_product (Convolution.controls.of_sob hu.right) hL hv.right).mono ht,
    rough_gap (rough_mul hL hu (asRough hv))⟩

def inverseCost (p : Model) (γ K A C : ℝ) :=
  K*C+(2/γ*(cost p (order p)*(K*C)*A+C)+2*(K*C))

lemma inverseCost_pos (p : Model) (hg : 0 < γ) (hk : 0 < K) (ha : 0 < A) (hc : 0 < C) :
    0 < inverseCost p γ K A C := by
  have := cost_pos p (order p)
  unfold inverseCost
  positivity

lemma inverse_estimate (hL : 0 < p.L) (hh : 1 ≤ p.h) (hg : 0 < γ)
    (hc : Convolution.controls p (order p) (u-flat (-γ)) (γ/4))
    (hl : Linear p n u w y) (hl' : Linear p 0 u' w' y') (he : scale p n ≤ ε)
    (hu : Smooth p ε u u' A) (hy : Rough p ε y y' C)
    (hw : Sob p (order p) w (K*C)) (hw' : Sob p (order p) w' (K*C)) :
    Weak p ε w w' (inverseCost p γ K A C) := by
  have ha := hu.left.nn
  have hb := hy.left.nn
  have hd := hw.nn
  have hr := (scale_pos _ _).le.trans he
  have hp := cost_pos p (order p)
  have ht : K*C ≤ inverseCost p γ K A C := le_add_of_nonneg_right (by positivity)
  refine ⟨hw.mono ht,hw'.mono ht,(hl.compare hl' hL hg hh hc hw').trans ?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hu.gap (mul_nonneg hp.le hd)) (rough_gap hy))
    (by positivity : 0 ≤ 2/γ))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hd) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  unfold inverseCost
  rw [add_mul (K*C)]
  exact (le_of_eq (by ring)).trans (le_add_of_nonneg_left (mul_nonneg hd hr))

end FoldExit.Correction
