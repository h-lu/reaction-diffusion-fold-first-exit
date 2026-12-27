module

public import Solution.Correction.MixedProduct

public section

/-! # Damped inverse on the retained field and on the difference of two fields -/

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

lemma multiplier_shift (hL : 0 < p.L) (u w : X) (γ : ℝ) :
    specMul p u w-γ • w = specMul p (u-flat γ) w := by
  refine values_ext hL fun x _ => ?_
  simp only [value_subtract hL,value_specMul hL,value_smul,Spectral.value_flat]
  ring

lemma Linear.inverse (hl : Linear p n u w y) (hL : 0 < p.L) (hg : 0 < γ)
    (hc : Convolution.controls p k (u-flat (-γ)) (γ/4)) (hj : j ≤ k+2) :
    ‖lower p j w‖ ≤ 2/γ * ‖lower p j y‖ := by
  have hi := energy_inverse hg hl.2 j
  have he : proj n (specMul p u w+y)-(-γ) • w = proj n (specMul p (u-flat (-γ)) w+y) := by
    rw [← multiplier_shift hL,sub_add_eq_add_sub,← projCLM_eq_proj n (_-_),
      map_sub,map_smul,projCLM_eq_proj,projCLM_eq_proj,hl.1]
  rw [he,lower_proj] at hi
  have hm := hi.trans (norm_proj_le _ _)
  rw [map_add] at hm
  have ht := hm.trans ((norm_add_le _ _).trans (add_le_add (hc.apply hL hj w) le_rfl))
  field_simp
  linarith only [ht,mul_nonneg hg.le (norm_nonneg (lower p j w))]

lemma Linear.compare (hl : Linear p n u w y) (hl' : Linear p 0 u' w' y')
    (hL : 0 < p.L) (hg : 0 < γ) (hh : 1 ≤ p.h)
    (hc : Convolution.controls p (order p) (u-flat (-γ)) (γ/4))
    (hw : Sob p (order p) w' A) :
    weak p (order p) (w'-w) ≤
      2/γ*(cost p (order p)*A*‖lower p (order p) (u'-u)‖ + weak p (order p) (y'-y)) +
        2*(scale p n*A) := by
  have ht := hl'.2
  rw [proj_zero] at ht
  have hi := projected_inverse hg hl.2 ht hl.1 (order p+2)
  have he : specMul p u' w'+y'-(specMul p u w+y)-(-γ) • (w'-w) =
      specMul p (u-flat (-γ)) (w'-w)+specMul p (u'-u) w'+(y'-y) := by
    rw [← multiplier_shift hL]
    refine values_ext hL fun x _ => ?_
    simp only [value_add hL,value_subtract hL,value_specMul hL,value_smul]
    ring
  rw [he] at hi
  have hm := (weak_add p (order p) _ (y'-y)).trans
    (add_le_add ((weak_add _ _ _ _).trans
      (add_le_add (hc.apply hL le_rfl (w'-w)) (mixed hL (shifted_of hw) (u'-u)))) le_rfl)
  have hb := hi.trans (add_le_add hm (mul_le_mul_of_nonneg_left (tail_weak hh hw n) hg.le))
  unfold weak at *
  field_simp
  linarith only [hb,mul_nonneg hg.le (norm_nonneg (lower p (order p+2) (w'-w)))]

end FoldExit.Correction
