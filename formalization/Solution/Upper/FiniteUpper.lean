module

public import Solution.Upper.PathRates
public import Solution.Accuracy.TargetCriteria

public section

/-! # Uniform sharp upper scale and compact little-o for all observations -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Upper
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError FoldExit.Transport
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T e σ L c r δ : ℝ} {x : Input} {U : Set Input}
  {i j n N l d : ℕ} {h : Setup ip B m E b θ I} {P : Paths h l e σ}
  {G₀ : SpatialWindow ip} {H : OperatorWindow ip} {f : ℕ → Input → Exit} {A₀ : Airy}

theorem uniform_upper (h : Setup ip B m E b θ I) (Q : PassageBox ip B m E)
    (G₀ : SpatialWindow ip) (H : OperatorWindow ip) (hi : I.idx = some d)
    (hr : r ≤ min B.r b) (hd : δ ≤ min B.δ b) :
    ∃ M > (0:ℝ), ∃ N > (0:ℕ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n ≥ N,
      ∀ x ∈ ball p ⟨B.b,B.ρ,r,δ⟩, Estimates p m n d e x true M := by
  obtain ⟨C,hC,hb⟩ := bounded_clocks h.H h.smooth 2
  obtain ⟨K,hK,hv⟩ := valid_eventually h Q G₀ H (p.h+d+1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    (Leakage.large_eventually ip.rp.fc.fb.hL))
  refine ⟨constant h K*(C+1),mul_pos (constant_pos h hK) (by positivity),N,(hN N le_rfl).1,?_⟩
  filter_upwards [hv] with e v n hn x hx
  obtain ⟨hu,hy⟩ := subdata hr hd hx
  obtain ⟨hn₀,hn'⟩ := hN n hn
  refine v.estimate hK hi hC.le (by linarith) (fun _ => by linarith)
    hn' (hb n hn₀) ⟨trivial,hu⟩ hy ?_
  rw [add_sub_cancel_left,one_mul]
  exact Estimate.resolution_ge p n d v.param.1.le

theorem compact_upper (h : Setup ip B m E b θ I) (Q : PassageBox ip B m E)
    (G₀ : SpatialWindow ip) (H : OperatorWindow ip) (hi : I.idx = some d)
    (hr : r ≤ min B.r b) (hd : δ ≤ min B.δ b) :
    Accuracy.compactAccuracy p ⟨B.b,B.ρ,r,δ⟩ m d := by
  intro N ε hn he o U hu hc c hc'
  obtain ⟨K,hK,hv⟩ := valid_eventually h Q G₀ H (p.h+d+1+1)
  have hp := constant_pos h hK
  let C := c/2/constant h K
  have hC : 0 < C := by unfold C; positivity
  have hL := ip.rp.fc.fb.hL
  filter_upwards [he.eventually hv,hn.eventually (Leakage.large_eventually hL),
    hn.eventually (compact_clocks h.H h.W.region h.heR h.hh h.smooth hc 2 hC),
    hn.eventually (small_tail hL hC (p.h+d+1))] with k v hn' ht hl x hx
  obtain ⟨hb,hy⟩ := subdata hr hd (hu hx)
  rw [show c = constant h K*(C+C) by unfold C; field_simp; ring]
  apply Estimates.all
  refine v.estimate hK hi hC.le (le_add_of_nonneg_right hC.le) (by simp) hn' ht ⟨hx,hb⟩ hy ?_
  rw [add_sub_cancel_left]
  exact hl.trans (mul_le_mul_of_nonneg_left (Estimate.resolution_ge _ _ _ v.param.1.le) hC.le)

end FoldExit.Upper
