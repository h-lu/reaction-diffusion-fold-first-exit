module

public import Solution.Correction.InteriorPair

public section

/-! # Comparison of the damped inverses in all intermediate negative norms -/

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

lemma interior_linear (hl : Linear p n u w y) (hl' : Linear p 0 u' w' y')
    (hL : 0 < p.L) (hg : 0 < γ) (hj : j ≤ order p+2)
    (hc : Convolution.controls p (order p) (u-flat (-γ)) (γ/4))
    (hw : Sob p (tailOrder p) w' M) (hu : InteriorPair p j n u u' A)
    (hy : InteriorPair p j n y y' C) :
    ‖lower p j (w'-w)‖ ≤
      ((2*(cost p (tailOrder p)*M*A+C)/γ+2*M)*2)*scale p n := by
  have ht := hl'.2
  rw [proj_zero] at ht
  have hi := projected_inverse hg hl.2 ht hl.1 j
  have he : specMul p u' w'+y'-(specMul p u w+y)-(-γ) • (w'-w) =
      specMul p (u-flat (-γ)) (w'-w)+specMul p w' (u'-u)+(y'-y) := by
    rw [← multiplier_shift hL]
    refine values_ext hL fun x _ => ?_
    simp only [value_add hL,value_subtract hL,value_specMul hL,value_smul]
    ring
  rw [he,map_add,map_add] at hi
  have hq := (lower_norm_le p j _).trans (scaled_tail hw n)
  rw [mul_comm M] at hq
  have hp := (cost_pos p (tailOrder p)).le
  have hb := (product_bound hL hw (hj.trans (Nat.add_le_add_right (order_le_tail p) 2))
    (u'-u)).trans (mul_le_mul_of_nonneg_left hu.gap (mul_nonneg hp hw.nn))
  have hh := hi.trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hc.apply hL hj _) hb)) hy.gap))
      (mul_le_mul_of_nonneg_left hq hg.le))
  rw [add_assoc (_/4*_),← mul_assoc (cost p _ * M),← add_mul] at hh
  rw [mul_assoc _ 2 (scale p n),two_mul (scale p n)]
  exact absorb_static hg (norm_nonneg _) (scale_pos _ _).le hw.nn
    (add_nonneg (mul_nonneg (mul_nonneg hp hw.nn) hu.left.nn) hy.left.nn)
    (scale_pos _ _).le hh

lemma Slice.pair_field (ha : Slice H a) (hf : regularOn φ h.R) :
    ∃ M > (0:ℝ), ∀ {n x t}, Interior H a n x t → ∀ j,
      InteriorPair p j n (field ip φ m n x t) (field ip φ m 0 x t) M := by
  obtain ⟨A,hA,hr⟩ := ha.field_regular hf (tailOrder p)
  obtain ⟨C,hC,hg⟩ := ha.field_gap hf
  refine ⟨A+C,by positivity,?_⟩
  intro n x t r j
  have hb := hr r.toOnPatch r.start
  exact InteriorPair.of_bounds (hb n) (hb 0) hC.le ((lower_norm_le _ _ _).trans (hg r))

lemma Slice.pair_inverse (ha : Slice H a) (hc : 0 < C) :
    ∃ M > (0:ℝ), ∀ {n x t j w w' y y'}, Interior H a n x t → j ≤ order p+2 →
      Linear p n (field ip (dx p.f) m n x t) w y →
      Linear p 0 (field ip (dx p.f) m 0 x t) w' y' →
      InteriorPair p j n y y' C → InteriorPair p j n w w' M := by
  obtain ⟨A,hA,hu⟩ := ha.pair_field (h.W.region.fast.partial (1,0,0))
  obtain ⟨K,hK,hb⟩ := ha.inverse (tailOrder p)
  have hg : 0 < damping p B := h.W.slope
  have := cost_pos p (tailOrder p)
  let L := (2*(cost p (tailOrder p)*(K*C)*A+C)/damping p B+2*(K*C))*2
  have hl : 0 < L := by unfold L; positivity
  refine ⟨K*C+L,by positivity,?_⟩
  intro n x t j w w' y y' r hj he he' hy
  have hr : OnPatch H 0 x t := ⟨r.member,r.near,r.time⟩
  have hw := hb hr r.start he' hy.right
  exact InteriorPair.of_bounds (hb r.toOnPatch r.start he hy.left) hw hl.le
    (interior_linear he he' ip.rp.fc.fb.hL hg hj (H.damped (r.zone n)) hw (hu r j) hy)

end FoldExit.Correction
