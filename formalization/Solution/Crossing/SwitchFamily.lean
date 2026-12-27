module

public import Solution.Crossing.AiryThreshold

public section

/-! # Uniform simultaneous comparison from the entrance through the fold -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Crossing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Transport.Paths h l e σ}
open FoldExit.Transport FoldExit.AiryPole FoldExit.AiryAsymp
variable {G₀ : SpatialWindow ip} {a U D₁ δ ξ τ : ℝ} {q : ScalarData} {g : Chart}
variable {Q : PassageBox ip B m E}
variable {N₀ R₀ : ℝ}

theorem switch_family (h : Setup ip B m E b θ I) (Q : PassageBox ip B m E)
    (G₀ : SpatialWindow ip) (H : OperatorWindow ip) (l : ℕ) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∃ K > (0:ℝ), ∃ b₀ ∈ Ioc (0:ℝ) 1, ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ {σ} (P : Paths h l e σ), σ ≤ b₀*η e^2 → Switch P δ K := by
  obtain ⟨δ,hδ,hr⟩ := uniform_ramps Q h.hh G₀ H
  obtain ⟨ξ,hξ,hj⟩ := common_start h Q l hδ.1
  obtain ⟨c⟩ := control_exists h l H
  obtain ⟨d⟩ := factors_exist c Q.speed
  let R := outerThreshold h Q.C
  have hR := threshold_one h Q.C
  obtain ⟨A,hA,ha⟩ := compact_slopes Q h.hh G₀ H R hδ.1
  let K := R+radius+A
  have hp : 0 < K := add_pos (add_pos (zero_lt_one.trans_le hR) radius_pos) hA
  have hk : 0 < d.innerCost K :=
    (add_pos d.outer_pos one_pos).trans_le (d.cost_le Q.speed hp.le)
  obtain ⟨b₀,hb,hξ',hc⟩ := small_choices d hk hξ
  refine ⟨δ,hδ,switchCost d (d.innerCost K),mul_pos (mul_pos c.width_pos d.positive) hk,
    b₀,hb,?_⟩
  have h₀ : 0 < B.b/4 := by have := h.H.hb.1; positivity
  filter_upwards [hr,ha,hc,eta_square_small R h₀] with e hr' ha' hc' he σ P hs
  have hq := hj P hr' (hs.trans (mul_le_mul_of_nonneg_right hξ' (sq_nonneg _)))
  obtain ⟨g,hl⟩ := hc' P hs
  obtain ⟨ho,hi⟩ := join_times P hR hδ he hq ha' hA
  exact switch_of_compare d hq (hi.start.trans hi.le) hk (cross_fold ho hi Q.speed le_rfl hl g)

end FoldExit.Crossing
