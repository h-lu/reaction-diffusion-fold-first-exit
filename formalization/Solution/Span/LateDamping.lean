module

public import Solution.Span.FenceComparison
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Outer damping after an arbitrary positive slow entrance time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Span
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f g : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}

def thresholdAt (h : Setup ip B m E b θ I) (a C : ℝ) :=
  let c := lagData h
  max (max c.M (4*c.K/B.ρ)) (C*trackBound h.S c B.ρ*((Real.sqrt B.b*a)⁻¹+1)/dampingRate B.b)

lemma threshold_ge (h : Setup ip B m E b θ I) (a C : ℝ) : 1 ≤ thresholdAt h a C :=
  (lagData h).hM.trans (le_max_of_le_left (le_max_left _ _))

def root (Z ε t : ℝ) := Real.sqrt (Z-ε*t)

lemma damping (j : VelocityBounds ip.rp.fc C) (Q : Entry h.S h.J h.q₀ 0 ε x z₀ r)
    (ha : 0 < a) (hM : thresholdAt h a C ≤ M) (hx : t ∈ Ioc 0 r.t) (hs : a ≤ ε*t)
    (hr : M*η ε^2 ≤ z₀.T-ε*t) :
    slopeAt ip r t ≤ -dampingRate B.b * root z₀.T ε t := by
  let c := lagData h
  have hc : max c.M (4*c.K/B.ρ) ≤ M := (le_max_left _ _).trans hM
  have hm := (threshold_ge h a C).trans hM
  have hp := Q.he.1
  have hd : ε*t ∈ Icc 0 (z₀.T - M*η ε^2) :=
    ⟨ha.le.trans hs,by linarith only [hr]⟩
  have hu := Q.tracking c hc hd
  dsimp only at hu
  rw [mul_div_cancel_left₀ _ hp.ne'] at hu
  obtain ⟨_,hon,_,hf,_⟩ := hu
  have hh := entry_height Q c hx
    ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hc) (sq_nonneg _)).trans hr)
  have hl := lower_damping Q.hb.1 hon hh
  have hv := Q.small_fields t (Ioc_subset_Icc_self hx)
  have hb := (at_lower (u := r.u t) j hon
    ((lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) _ 0).trans_lt hv.1) hv.2).trans
      (mul_le_mul_of_nonneg_left hf (zero_le_one.trans j.one))
  rw [← mul_assoc] at hb
  have ht' : (z₀.T-ε*t) ≤ 1 := (sub_le_self _ hd.1).trans Q.time
  have h₁ := outer_absorption hp hm hr ht' (damping_pos Q.hb.1)
    (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) ha.le))
    (mul_nonneg (zero_le_one.trans j.one) (trackBound_pos h.S c B.ρ).le)
    ((le_max_right _ _).trans hM) (exponential_entry Q.hb.1 ha hp hs)
  have h₂ := (le_abs_self _).trans (hb.trans h₁)
  change 2*dampingRate B.b*Real.sqrt ((z₀.T-ε*t)) ≤
    -slope ip ((chart ip).low (r.v t)) (r.v t) at hl
  change slopeAt ip r t - slope ip ((chart ip).low (r.v t)) (r.v t) ≤
    dampingRate B.b * Real.sqrt ((z₀.T-ε*t)) at h₂
  unfold root
  linarith only [hl,h₂]

end FoldExit.Span
