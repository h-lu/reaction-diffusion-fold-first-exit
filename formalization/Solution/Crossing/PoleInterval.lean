module

public import Solution.Crossing.OutgoingWindow

@[expose] public section

/-! # Uniform outgoing data at all times in a fixed band before the pole -/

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

structure BandWidth (K R Y δ : ℝ) : Prop where
  pos : 0 < δ
  unit : 2*δ ≤ 1
  range : 2*δ ≤ R
  near : K*(2*δ)*(Y+2) ≤ 1/2

lemma band_width (hk : 0 < K) (hr : 0 < R) (hy : 0 < Y) :
    ∃ δ, BandWidth K R Y δ := by
  let δ := min (min (1/2) (R/2)) (1/(4*K*(Y+2)))
  have h₁ : δ ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : δ ≤ R/2 := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : δ ≤ 1/(4*K*(Y+2)) := min_le_right _ _
  refine ⟨δ,by unfold δ; positivity,by linarith only [h₁],by linarith only [h₂],?_⟩
  linarith only [(le_div_iff₀ (by positivity)).mp h₃]

lemma pole_interval (f : Flight S J q₀ n e x z r G₀ H a M w K C L R U N₀)
    (hd : ‖r.v (fastTime z e (-1))-z.v‖ ≤ D₁*η e^2) (hy : 1 ≤ Y)
    (hc : sourceCost S H U D₁ ≤ Y^2/16) (hδ : BandWidth K R Y δ)
    (hm : 1 ≤ R₀) (j : CompactRange e a K C R₀ (δ/2))
    (hf : ∀ s ∈ Icc (-R₀) (pole ip n z-δ/2),
      Profile (ScalarData.ofContact ip.rp.fc n z w) s A)
    (ha : a^16 ≤ δ/4) (hl : (32*compactSize K A)*a^31 ≤ 1)
    (hs : pole ip n z-s ∈ Icc (δ/2) (2*δ)) : Ramp p B n e r (fastTime z e s) δ := by
  let q := ScalarData.ofContact ip.rp.fc n z w
  have hq : q.bounded K := f.estimates.coeff
  have hp : 0 < pole ip n z := hq.delay
  have ht : -1 ≤ s := by linarith only [hs.2,hδ.unit,hp]
  have hi : s ∈ Icc (-R₀) (pole ip n z-δ/2) :=
    ⟨(neg_le_neg hm).trans ht,by linarith only [hs.1]⟩
  have hv := hf s hi
  have hu := (compact_mean f.toArrival j hv hi).2.2.2
  have he := error_unit f.powers (compactSize_pos hq.pos hv.pos).le hl
  have hY := zero_lt_one.trans_le hy
  have hj := f.jets q hq f.control s
    ⟨(half_pos hδ.pos).trans_le hs.1,hs.2.trans hδ.range⟩
  have h₁ := positive_profile hq hj (add_pos hY one_pos) (by
    have hh : K*(q.pole-s) ≤ K*(2*δ) := mul_le_mul_of_nonneg_left hs.2 hq.pos.le
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ Y+2 by positivity),hδ.near])
  have hx := (abs_le.mp (hu.trans he)).1
  refine flight_ramp f hd hy hc hδ.pos ht hs.1 ha ?_
  unfold q at h₁
  have := eta_positive f.he.1
  linarith only [hx,mul_le_mul_of_nonneg_left h₁ this.le,this]

end FoldExit.Crossing
