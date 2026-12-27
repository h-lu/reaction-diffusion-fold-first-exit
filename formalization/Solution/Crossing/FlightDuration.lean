module

public import Solution.Crossing.ScaledLocation

@[expose] public section

/-! # A fixed earlier observation and the total remaining flight length -/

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

lemma fast_span (z : Contact) (he : 0 < e) (s t : ℝ) :
    η e*(fastTime z e t-fastTime z e s) = t-s := by
  rw [fastTime_eq z he,fastTime_eq z he,add_sub_add_left_eq_sub,← sub_div,
    mul_div_cancel₀ _ (eta_positive he).ne']

lemma phase_span (he : 0 < e) (hd : η e*(t-s) ≤ L) :
    e*(t-s) ≤ L*η e^2 := by
  have hb := mul_le_mul_of_nonneg_right hd (sq_nonneg (η e))
  refine le_trans ?_ hb
  apply le_of_eq
  linear_combination -(t-s)*eta_cube he

lemma flight_span (f : Flight S J q₀ n e x z r G₀ H a M w K C L R U N₀) :
    η e*(r.t-fastTime z e (-1)) ≤ radius+2 := by
  let q := ScalarData.ofContact ip.rp.fc n z w
  have hb := f.elapsed f.terminal f.reached.le
  have hd : η e*(r.t-cutTime q z e a) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (eta_positive f.he.1).le) ?_
    have hp := f.powers.pos
    rw [f.powers.eta,show (32:ℕ) = 16+16 from rfl,pow_add,
      mul_assoc,mul_div_cancel₀ _ (by positivity),mul_comm]
    exact f.limits.short
  have hs : η e*(cutTime q z e a - fastTime z e (-1)) = q.pole-a^16- -1 :=
    fast_span z f.he.1 _ _
  have hp : q.pole+64 ≤ radius := pole_radius f.estimates.coeff
  linarith only [hd,hs,hp,pow_nonneg f.powers.pos.le 16]

def travelCost (H : OperatorWindow ip) (b D₁ : ℝ) := actualRate H b*(radius+2)+D₁

lemma flight_slow (f : Flight S J q₀ n e x z r G₀ H a M w K C L R U N₀)
    (hd : ‖r.v (fastTime z e (-1))-z.v‖ ≤ D₁*η e^2)
    (ht : t ∈ Icc (fastTime z e (-1)) r.t) :
    observedTime z r e a t ∧ ‖r.v t-z.v‖ ≤ travelCost H B.b D₁*η e^2 := by
  have h₀ : Inner.allowed z r e a (-1) := by
    refine ⟨?_,ht.1.trans ht.2⟩
    rw [abs_neg,abs_one]
    linarith only [f.limits.room,radius_pos]
  have ht' := observedTime.interval (s := fastTime z e (-1)) ⟨_,h₀,rfl⟩ f.he.1 f.terminal ht
  have hn : nearby e z r t := by
    obtain ⟨s,hs,he⟩ := ht'
    rw [← he]
    exact f.near hs
  have hh := f.variation (f.near h₀) hn ht.1
  have hw := phase_span f.he.1 ((mul_le_mul_of_nonneg_left
    (sub_le_sub ht.2 (le_refl _)) (eta_positive f.he.1).le).trans (flight_span f))
  exact ⟨ht',(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (hh.trans (mul_le_mul_of_nonneg_left hw
      (actualRate_pos H f.hb.1).le)) hd).trans_eq (by unfold travelCost; ring))⟩

end FoldExit.Crossing
