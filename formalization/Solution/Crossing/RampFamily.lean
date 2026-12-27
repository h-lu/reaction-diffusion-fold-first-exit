module

public import Solution.Crossing.ReferenceSlow

@[expose] public section

/-! # One pre-pole band for every spectral rank and all entrance data -/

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

def rampFamily (ip : IncomingParams p) (B : Box) (m : Family) (e δ : ℝ) :=
  ∀ n, ∀ x ∈ ball p B, ∀ s : ℝ, pole ip n (contact p n m x) - s ∈ Icc (δ/2) (2*δ) →
    Ramp p B n e (m.run n e x) (fastTime (contact p n m x) e s) δ

theorem uniform_ramps (Q : PassageBox ip B m E) (hh : 1 ≤ p.h)
    (G₀ : SpatialWindow ip) (H : OperatorWindow ip) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ᶠ e in 𝓝[>] (0:ℝ), rampFamily ip B m e δ := by
  obtain ⟨D₁,_,hd⟩ := reference_slow Q hh G₀ H
  obtain ⟨K,hk,C,_,L,_,R,hr,U,_,hb⟩ := Q.flights hh G₀ H
  obtain ⟨Y,hy,hc⟩ := sufficient_offset (sourceCost Q.layer.S H U D₁)
  obtain ⟨δ,hδ⟩ := band_width (zero_lt_one.trans_le hk) hr.1 (zero_lt_one.trans_le hy)
  obtain ⟨A,_,ha⟩ := compact_profile K C 1 (half_pos hδ.pos)
  refine ⟨δ,⟨hδ.pos,by linarith only [hδ.unit]⟩,?_⟩
  have hp : 0 < δ/4 := by have := hδ.pos; positivity
  filter_upwards [hd,hb,compact_range K C 1 (half_pos hδ.pos),
    small_power 1 (by decide : 0 < 16) hp,
    small_power (32*compactSize K A) (by decide : 0 < 31) one_pos] with
      e he hf hj ht hl n x hx s hs
  obtain ⟨y,T,w,hw,_⟩ := Q.layer.correction n hx
  have f := hf n x hx y T w hw
  rw [one_mul] at ht
  let q := ScalarData.ofContact ip.rp.fc n (contact p n m x) w
  have hu : q.bounded K := f.estimates.coeff
  have hw' : ∀ t ∈ Icc (-1) (pole ip n (contact p n m x)-δ/2), Profile q t A := by
    intro t ht
    exact ha q hu f.control t ht
  exact pole_interval (A := A) (s := s) f (he n x hx) hy hc hδ le_rfl hj hw'
    ht.le hl.le hs

end FoldExit.Crossing
