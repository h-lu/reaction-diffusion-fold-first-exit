module

public import Solution.Correction.TwoOrders

public section

/-! # Testing rough products against smooth coefficients -/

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

lemma product_comm (hL : 0 < p.L) (u v : X) : specMul p u v = specMul p v u := by
  refine values_ext hL fun x _ => ?_
  rw [value_specMul hL,value_specMul hL,mul_comm]

lemma mixed (hL : 0 < p.L) (hv : shifted p k v C) (u : X) :
    weak p k (specMul p u v) ≤ cost p k*C*‖lower p k u‖ := by
  have hc := hv.nn
  have hp := cost_pos p k
  apply weak_test (by positivity)
  intro y A hy
  rw [product_comm hL u,move_product hL,product_comm hL v]
  exact (shifted_test (shifted_product hL hy hv) u).trans_eq (by ring)

lemma product_difference (hL : 0 < p.L) (u v u' v' : X) :
    specMul p u' v'-specMul p u v = specMul p u' (v'-v)+specMul p (u'-u) v := by
  refine values_ext hL fun x _ => ?_
  simp only [value_add hL,value_subtract hL,value_specMul hL]
  ring

lemma mixed_difference (hL : 0 < p.L) (hu : Sob p k u' A) (hv : shifted p k v C) :
    weak p k (specMul p u' v'-specMul p u v) ≤
      cost p k*A*weak p k (v'-v)+cost p k*C*‖lower p k (u'-u)‖ := by
  rw [product_difference hL]
  exact (weak_add _ _ _ _).trans (add_le_add (product_bound hL hu le_rfl _) (mixed hL hv _))

lemma weak_difference (hL : 0 < p.L) (hu : Sob p k u' A) (hv : Sob p k v C) :
    weak p k (specMul p u' v'-specMul p u v) ≤
      cost p k*A*weak p k (v'-v)+cost p k*C*weak p k (u'-u) := by
  rw [product_difference hL,product_comm hL (u'-u)]
  exact (weak_add _ _ _ _).trans
    (add_le_add (product_bound hL hu le_rfl _) (product_bound hL hv le_rfl _))

lemma velocity_shift (hv : Sob p k v A) (hs : Sob p k u C)
    (hl : lap p v (w-u)) : shifted p k w (A+(A+C)) := by
  have he : lower p 2 w = lower p 2 (v+u)-v := by
    have hh := lap_identity (v := u-w) (by rwa [neg_sub] : lap p v (-(u-w))) 0
    rw [lower_zero,zero_add,map_add,map_sub] at hh
    rw [map_add]
    conv_rhs => rhs; rw [hh]
    abel
  rw [shifted,he]
  exact (sob_sub (shifted_of (sob_add hv hs)) hv).mono (by linarith)

end FoldExit.Correction
