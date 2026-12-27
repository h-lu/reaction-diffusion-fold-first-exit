module

public import Solution.Correction.VelocityPair

@[expose] public section

/-! # The lag and the inhomogeneous first-order source on the incoming interval -/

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

abbrev lagAt (ip : IncomingParams p) (m : Family) (n : ℕ) (x : Input) (t : ℝ) :=
  incomingR ip.rp.fc n (slowPath p m n x t)

abbrev sourceAt (ip : IncomingParams p) (m : Family) (n : ℕ) (x : Input) (t : ℝ) :=
  incomingK ip.rp.fc n (slowPath p m n x t)

theorem Patch.pair_lag (H : Patch h) :
    ∃ C > (0:ℝ), ∀ {n x t}, OnPatch H n x t → 0 < t →
      Weak p (errorWeight p m n x t) (lagAt ip m n x t) (lagAt ip m 0 x t) C := by
  obtain ⟨A,ha,hu⟩ := H.pair_field (h.W.region.fast.partial (0,0,1))
  obtain ⟨C,hc,hv⟩ := H.pair_velocity
  obtain ⟨L,hl,htan⟩ := H.pair_tangent hc
  obtain ⟨M,hm,hb⟩ := H.pair_inverse (add_pos ha hl)
  refine ⟨M,hm,?_⟩
  intro n x t a ht
  obtain ⟨w,w',hp,he,he',hw⟩ := hv a ht
  exact hb a le_rfl ((a.root n).lag he) ((a.root 0).lag he')
    (asRough (((hu a le_rfl).lower (Nat.le_add_right _ 2)).sub (htan a le_rfl hp hw)))

theorem Patch.pair_source (H : Patch h) :
    ∃ C > (0:ℝ), ∀ {n x t}, OnPatch H n x t → 0 < t →
      Weak p (errorWeight p m n x t) (sourceAt ip m n x t) (sourceAt ip m 0 x t) C := by
  obtain ⟨A,ha,hu⟩ := H.pair_field (h.W.region.slow.partial (1,0,0))
  obtain ⟨C,hc,hv⟩ := H.pair_lag
  obtain ⟨L,hl,he⟩ := H.pair_field (h.W.region.slow.partial (0,0,1))
  have hp := add_pos (productCost_pos p ha hc) hl
  refine ⟨_,add_pos hp hp,?_⟩
  intro n x t a ht
  rw [sourceAt,sourceAt,(a.root n).correction h.W.region (a.zone n).range,
    (a.root 0).correction h.W.region (a.zone 0).range]
  exact project_gap h.hh (below_error (le_refl (errorWeight p m n x t)))
    ((weak_mul ip.rp.fc.fb.hL (hu a le_rfl) (hv a ht)).add
      ((he a le_rfl).lower (Nat.le_add_right _ 2)))

lemma Patch.source_bound (H : Patch h) :
    ∃ C > (0:ℝ), ∀ {n x t}, OnPatch H n x t → 0 < t →
      Sob p (order p) (sourceAt ip m n x t) C := by
  obtain ⟨C,hc,hs⟩ := H.pair_source
  exact ⟨C,hc,fun a ht => (hs a ht).left⟩

end FoldExit.Correction
