module

public import Solution.Correction.InteriorLinear

public section

/-! # Interior comparison of both contributions to the first-variation source -/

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

lemma Slice.pair_tangent (ha : Slice H a) (hc : 0 < C) :
    ∃ L > (0:ℝ), ∀ {n x t j w w'}, Interior H a n x t → j ≤ order p+2 →
      proj n w = w → InteriorPair p j n w w' C →
      InteriorPair p j n (Correction.tangent ip m n x t w) (Correction.tangent ip m 0 x t w') L := by
  obtain ⟨A,hA,hu⟩ := ha.pair_field (h.W.region.fast.partial (0,1,0))
  obtain ⟨L,hL,hl⟩ := ha.pair_inverse (pairProductCost_pos p hA hc)
  refine ⟨L,hL,?_⟩
  intro n x t j w w' r hj hp hw
  exact hl r hj ((r.root n).linear hp) ((r.root 0).linear (proj_zero w'))
    ((hu r j).mul hw ip.rp.fc.fb.hL hj)

lemma Slice.pair_lag (ha : Slice H a) :
    ∃ C > (0:ℝ), ∀ {n x t j}, Interior H a n x t → j ≤ order p+2 →
      InteriorPair p j n (lagAt ip m n x t) (lagAt ip m 0 x t) C := by
  obtain ⟨A,hA,hu⟩ := ha.pair_field (h.W.region.fast.partial (0,0,1))
  obtain ⟨M,hM,hv⟩ := ha.velocity (tailOrder p)
  obtain ⟨C,hC,hg⟩ := ha.velocity_gap
  obtain ⟨L,hl,htan⟩ := ha.pair_tangent (add_pos hM hC)
  obtain ⟨K,hk,hb⟩ := ha.pair_inverse (add_pos hA hl)
  refine ⟨K,hk,?_⟩
  intro n x t j r hj
  have ht := ha.pos.trans_le r.start
  obtain ⟨w,hp,he⟩ := r.velocity ht n
  obtain ⟨w',_,he'⟩ := r.velocity ht 0
  have hr : OnPatch H 0 x t := ⟨r.member,r.near,r.time⟩
  have hw := InteriorPair.of_bounds (hv r.toOnPatch r.start he) (hv hr r.start he') hC.le
    ((lower_norm_le p j _).trans (hg r he he'))
  exact hb r hj ((r.root n).lag he) ((r.root 0).lag he')
    ((hu r j).sub (htan r hj hp hw))

lemma Slice.pair_source (ha : Slice H a) :
    ∃ C > (0:ℝ), ∀ {n x t j}, Interior H a n x t → j ≤ order p+2 →
      InteriorPair p j n (sourceAt ip m n x t) (sourceAt ip m 0 x t) C := by
  obtain ⟨A,hA,hu⟩ := ha.pair_field (h.W.region.slow.partial (1,0,0))
  obtain ⟨C,hC,hv⟩ := ha.pair_lag
  obtain ⟨L,hl,he⟩ := ha.pair_field (h.W.region.slow.partial (0,0,1))
  have hp := add_pos (pairProductCost_pos p hA hC) hl
  refine ⟨_,add_pos hp hp,?_⟩
  intro n x t j r hj
  rw [sourceAt,sourceAt,(r.root n).correction h.W.region (r.zone n).range,
    (r.root 0).correction h.W.region (r.zone 0).range]
  exact (((hu r j).mul (hv r hj) ip.rp.fc.fb.hL hj).add (he r j)).project

lemma Slice.pair_drift (ha : Slice H a) (hc : 0 < C) :
    ∃ L > (0:ℝ), ∀ {n x t j w w'}, Interior H a n x t → j ≤ order p+2 →
      proj n w = w → InteriorPair p j n w w' C →
      InteriorPair p j n (driftAt ip m n x t w) (driftAt ip m 0 x t w') L := by
  obtain ⟨A,hA,hu⟩ := ha.pair_field (h.W.region.slow.partial (1,0,0))
  obtain ⟨L,hl,hv⟩ := ha.pair_field (h.W.region.slow.partial (0,1,0))
  obtain ⟨K,hk,htan⟩ := ha.pair_tangent hc
  have hp := add_pos (pairProductCost_pos p hA hk) (pairProductCost_pos p hl hc)
  refine ⟨_,add_pos hp hp,?_⟩
  intro n x t j w w' r hj hi hw
  have hy := htan r hj hi hw
  rw [r.drift,r.drift]
  exact (((hu r j).mul hy ip.rp.fc.fb.hL hj).add ((hv r j).mul hw ip.rp.fc.fb.hL hj)).project

end FoldExit.Correction
