module

public import Solution.Upper.AffineUpper

public section

/-! # The polynomial part of the affine exception with one coefficient system -/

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

theorem exceptional_power (h : Setup ip B m E b θ I) (Q : PassageBox ip B m E)
    (H : OperatorWindow ip) (hi : I.idx = none) (hr : r ≤ min B.r b) (hd : δ ≤ min B.δ b)
    (he : expansion p ⟨B.b,B.ρ,r,δ⟩ m A₀ f E') (hv : rapid p B m b E') :
    let B' : Box := ⟨B.b,B.ρ,r,δ⟩
    ∀ c > (0:ℝ), ∃ C > (0:ℝ), ∀ n > 0, ∀ x ∈ ball p B',
      leading (terms p n B' m A₀ f x) (terms p 0 B' m A₀ f x) ≤ C * q p n ^ (-c) ∧
      ∀ e ∈ Ioo 0 E', size (actual n m e x - actual 0 m e x) ≤
        C * (q p n ^ (-c) + e / q p n ^ (p.h+1)) := by
  intro B' c hc
  obtain ⟨K,hK,hb⟩ := affine_leading h Q.path H hi hr hd he c
  obtain ⟨M,_,hm⟩ := hv c hc
  refine ⟨max K M,hK.trans_le (le_max_left _ _),?_⟩
  intro n hn x hx
  have hp := (Real.rpow_pos_of_pos (q_pos p n) (-c)).le
  refine ⟨(hb n hn x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp),?_⟩
  intro e he'
  obtain ⟨hu,hy⟩ := subdata hr hd hx
  exact (hm n hn x hu hy e he').trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (add_nonneg hp (div_pos he'.1 (pow_pos (q_pos p n) _)).le))

lemma rapid.restrict {a : ℝ} (hv : rapid p B m b E') (ha : a ≤ E') : rapid p B m b a := by
  intro c hc
  obtain ⟨M,hM,hm⟩ := hv c hc
  exact ⟨M,hM,fun n hn x hx hy e he => hm n hn x hx hy e ⟨he.1,he.2.trans_le ha⟩⟩

end FoldExit.Upper
