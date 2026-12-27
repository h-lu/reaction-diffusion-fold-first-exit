module

public import Solution.Transport.InnerEstimate
public import Solution.Inner.FlightFamily
public import Solution.Inner.InnerWindow

@[expose] public section

/-! # Location on fixed compact intervals in Airy time -/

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

abbrev pole (ip : IncomingParams p) (n : ℕ) (z : Contact) :=
  delay p n (buildChart ip.rp.fc n) z standardAiry

lemma error_unit (j : Scale e a) (hc : 0 ≤ C) (hb : (32*C)*a^31 ≤ 1) :
    C*η e^2*ell e ≤ η e := by
  have hp := j.pos
  rw [j.eta]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans j.log) (by positivity :
    0 ≤ C*(a^32)^2)).trans ?_
  have hx := mul_le_mul_of_nonneg_right hb (pow_nonneg hp.le 32)
  rw [one_mul] at hx
  refine le_trans ?_ hx
  apply le_of_eq
  field_simp

lemma positive_profile (h : q.bounded K) (j : EndpointJet q s L) (hY : 0 < Y)
    (hr : K*(q.pole-s)*(Y+1) ≤ 1/2) : Y+1 ≤ q.W s := by
  have hu := (abs_le.mp (j.mean.trans j.half)).1
  apply le_of_mul_le_mul_left _ (mul_pos h.kpos j.gap)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.fold.2 j.gap.le)
    (add_pos hY one_pos).le).trans (by linarith only [hu,hr])

lemma compact_mean (f : Arrival S J q₀ n e x z r G₀ H a M w K C)
    (j : CompactRange e a K C R δ)
    (hf : Profile (ScalarData.ofContact ip.rp.fc n z w) s L)
    (hs : s ∈ Icc (-R) (pole ip n z-δ)) :
    let g := buildChart ip.rp.fc n
    let q := ScalarData.ofContact ip.rp.fc n z w
    let t := fastTime z e s
    Inner.allowed z r e a s ∧ t < r.t ∧
    |offset g z r t| ≤ (L+compactSize K L)*η e ∧
    |offset g z r t-η e*q.W s| ≤ compactSize K L*η e^2*ell e := by
  intro g q t
  have hq : s ∈ Icc (-R) (q.pole-δ) := hs
  obtain ⟨hi,_,hd⟩ := f.estimates.compact_errors f.range f.control j hq
  have hb := hf.mean_estimate f.estimates.coeff (f.estimates.before hi.2) f.he.1 j.log hd
  have ha := f.interval f.observation hi
  refine ⟨ha,((fastTime_monotone z f.he.1).monotone hi.2).trans_lt f.reached,?_⟩
  rw [show offset g z r t = η e*scaledMean g z r e s from (offset_at f.he.1).symm]
  refine ⟨?_,hb.2⟩
  rw [abs_mul,abs_of_pos (eta_positive f.he.1),mul_comm]
  exact mul_le_mul_of_nonneg_right hb.1 (eta_positive f.he.1).le

end FoldExit.Crossing
