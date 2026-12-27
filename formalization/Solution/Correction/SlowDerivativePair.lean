module

public import Solution.Correction.LagPair

@[expose] public section

/-! # The reduced linear part in strong and weak norms -/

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

abbrev driftAt (ip : IncomingParams p) (m : Family) (n : ℕ) (x : Input) (t : ℝ) :=
  slowD ip n (slowPath p m n x t)

lemma OnPatch.drift (a : OnPatch H n x t) (j : ℕ) (w : X) :
    driftAt ip m j x t w = proj j (Q (row p (field ip (dx p.g) m j x t)
      (field ip (dy p.g) m j x t) (tangent ip m j x t w) w)) := by
  have hc := h.H.charts j
  rw [h.H.graph] at hc
  exact (a.root j).source hc h.W.region (a.zone j).range w

lemma Patch.drift_bound (H : Patch h) (hj : j ≤ order p) :
    ∃ M > (0:ℝ), ∀ {n x t w C}, OnPatch H n x t → proj n w = w → Sob p j w C →
      Sob p j (driftAt ip m n x t w) (M*C) := by
  obtain ⟨A,ha,hu⟩ := H.multiplier (h.W.region.slow.partial (1,0,0))
  obtain ⟨L,hl,hv⟩ := H.multiplier (h.W.region.slow.partial (0,1,0))
  obtain ⟨K,hk,htan⟩ := H.lower_gain hj
  refine ⟨A*K+L,by positivity,?_⟩
  intro n x t w C a hp hw
  have hz := a.zone n
  have hs := hu hz hz
  have hr := hv hz hz
  rw [self_along] at hs hr
  have hy := htan (a.root n) hz hp (shifted_of hw)
  rw [a.drift,row,add_mul,mul_assoc]
  exact sob_proj (sob_Q (sob_add (strong_product (control_drop hs hj) ip.rp.fc.fb.hL hy)
    (strong_product (control_drop hr hj) ip.rp.fc.fb.hL hw))) n

theorem Patch.pair_drift (H : Patch h) (hc : 0 < C) :
    ∃ L > (0:ℝ), ∀ {n x t ε w w'}, OnPatch H n x t → errorWeight p m n x t ≤ ε →
      proj n w = w → Weak p ε w w' C →
      Weak p ε (driftAt ip m n x t w) (driftAt ip m 0 x t w') L := by
  obtain ⟨A,ha,hu⟩ := H.pair_field (h.W.region.slow.partial (1,0,0))
  obtain ⟨L,hl,hv⟩ := H.pair_field (h.W.region.slow.partial (0,1,0))
  obtain ⟨K,hk,htan⟩ := H.pair_tangent hc
  have hp := add_pos (productCost_pos p ha hk) (productCost_pos p hl hc)
  refine ⟨_,add_pos hp hp,?_⟩
  intro n x t ε w w' a he hi hw
  have hy := htan a he hi (asRough hw)
  rw [a.drift,a.drift]
  exact project_gap h.hh (below_error he)
    ((weak_mul ip.rp.fc.fb.hL (hu a he) hy).add (weak_mul ip.rp.fc.fb.hL (hv a he) hw))

end FoldExit.Correction
