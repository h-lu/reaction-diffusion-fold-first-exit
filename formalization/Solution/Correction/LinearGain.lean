module

public import Solution.Correction.LinearInverse

public section

/-! # Two orders of elliptic regularization with constants uniform in rank -/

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

lemma Linear.rewrite (hl : Linear p n u w y) :
    w = lower p 2 w + proj n (lower p 2 (specMul p u w)) + proj n (lower p 2 y) := by
  have he := lap_identity hl.2 0
  rw [lower_zero,zero_add,map_add,lower_proj,map_add,← projCLM_eq_proj,map_add,
    projCLM_eq_proj,projCLM_eq_proj,← add_assoc] at he
  exact he

lemma Linear.base (hl : Linear p n u w y) (hL : 0 < p.L) (hg : 0 < γ)
    (hc : Convolution.controls p k (u-flat (-γ)) (γ/4))
    (ha : Convolution.controls p k u L) (hy : shifted p 0 y C) :
    Sob p 0 w ((2/γ+L*(2/γ)+1)*C) := by
  have hw := (hl.inverse hL hg hc (by omega : 2 ≤ k+2)).trans
    (mul_le_mul_of_nonneg_left hy.norm (by positivity))
  have hn : 0 ≤ L := by
    obtain ⟨A,hu,he⟩ := ha
    exact (mul_nonneg (cost_pos _ _).le hu.nn).trans he
  have hb := (ha.apply hL (by omega : 2 ≤ k+2) w).trans (mul_le_mul_of_nonneg_left hw hn)
  rw [hl.rewrite]
  exact (sob_add (sob_add (sob_zero.mpr hw) (sob_proj (sob_zero.mpr hb) n))
    (sob_proj hy n)).mono (by ring_nf; exact le_rfl)

lemma control_drop (ha : Convolution.controls p k u L) (hj : j ≤ k) :
    Convolution.controls p j u L := by
  obtain ⟨A,hu,he⟩ := ha
  have hm : cost p j ≤ cost p k := by unfold cost prodCost; gcongr; norm_num
  exact ⟨A,hu.drop hj,(mul_le_mul_of_nonneg_right hm hu.nn).trans he⟩

lemma Linear.gain (hl : Linear p n u w y) (hL : 0 < p.L) (ha : Convolution.controls p k u L)
    (hw : Sob p k w A) (hy : shifted p j y C) (hj : j ≤ k+2) : Sob p j w (A+L*A+C) := by
  have hs := ((lower_lift p k 2 _ _).mpr (strong_product ha hL hw)).drop hj
  rw [hl.rewrite]
  exact sob_add (sob_add (((lower_lift p k 2 _ _).mpr hw).drop hj) (sob_proj hs n)) (sob_proj hy n)

theorem linear_gain (p : Model) (k : ℕ) (hL : 0 < p.L) (hg : 0 < γ) (ha : 0 < L) :
    ∃ K > (0:ℝ), ∀ {n : ℕ} {u w y : X} {C : ℝ}, Linear p n u w y →
      Convolution.controls p k (u-flat (-γ)) (γ/4) → Convolution.controls p k u L →
      shifted p k y C → Sob p k w (K*C) := by
  induction k with
  | zero =>
    exact ⟨2/γ+L*(2/γ)+1,by positivity,
      fun hl hc hu hy => hl.base hL hg hc hu hy⟩
  | succ k ih =>
    obtain ⟨K,hK,hb⟩ := ih
    refine ⟨K+L*K+1,by positivity,?_⟩
    intro n u w y C hl hc hu hy
    have hj := Nat.le_succ k
    have hd := control_drop hu hj
    have hw := hb hl (control_drop hc hj) hd (hy.drop hj)
    exact (hl.gain hL hd hw hy (by omega)).mono (by ring_nf; exact le_rfl)

end FoldExit.Correction
