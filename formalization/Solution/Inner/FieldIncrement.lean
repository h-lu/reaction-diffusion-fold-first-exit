module

public import Solution.Inner.FlightInterval

@[expose] public section

/-! # The slow displacement after transport through the outgoing interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp
variable {R σ L U P : ℝ} {ψ : X}
variable {T : ℝ}
variable {N : ℝ} {q : ScalarData} {g : Chart}
open MeasureTheory FoldExit.Outgoing
variable {k c l : ℝ} {f : ℝ → ℝ} {G₀ : ℝ → X}

def incrementCost (K C Y d : ℝ) :=
  2*fieldEnvelope K (envelope K C)+3*Y+|d| *(32*K)

lemma increment_size (h : Scale e a) (hk : 0 < K) (hy : 0 ≤ Y) (hs : 0 ≤ s)
    (hf : s ≤ e*(32*K/a^16)) (d : ℝ) :
    2*(fieldEnvelope K (envelope K C)*e*a^6)+e*(3*Y*a^9)+d*a^28*s ≤
      incrementCost K C Y d*e*a^6 := by
  have ha := h.pos
  have he := h.eps
  have hm := mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self d) (pow_nonneg ha.le 28)) hf hs
    (by positivity)
  rw [show |d| *a^28*(e*(32*K/a^16)) = |d| *(32*K)*e*a^12 by field_simp] at hm
  unfold incrementCost
  linarith only [hm,mul_le_mul_of_nonneg_left (h.order (by decide : 6 ≤ 9))
    (show 0 ≤ e*Y by positivity),mul_le_mul_of_nonneg_left (h.order (by decide : 6 ≤ 12))
      (show 0 ≤ |d| *(32*K)*e by positivity)]

def heatFlight {b : ℝ} (S : StripData ip D b) (J : LagRates) (ρ M U Y : ℝ)
    (H : SpatialWindow ip) (A : OperatorWindow ip) (K : ℝ) :=
  flightHeatCost H A b M Y (fieldRateCost ip K (flightCost S J ρ M A U) (freezeCost S J ρ M U A))

theorem Flight.increment (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P)
    (hz : HeatBounds p z (psi p n (buildChart ip.rp.fc n) z) w a Y) :
    let g := buildChart ip.rp.fc n
    let s := flightStart ip n z w e a
    let err := fun t => r.v t-z.v-fieldTrial p n g z r w e (e*t)
    ‖err r.t-err s‖ ≤ incrementCost K C Y (heatFlight S J B.ρ M U Y H A K)*e*a^6 := by
  intro g s err
  let b := e*r.t
  let l := e*s
  let u := fun θ => r.v (θ/e)
  let d := heatFlight S J B.ρ M U Y H A K
  have he := h.he.1
  obtain ⟨hm,hc,hd,hf⟩ := h.interval
  obtain ⟨v₀,h₀,hv⟩ := h.initial_field hz hd
  have h₁ : u l = r.v s := by unfold u l; rw [mul_div_cancel_left₀ _ he.ne']
  have h₂ : u b = r.v r.t := by unfold u b; rw [mul_div_cancel_left₀ _ he.ne']
  have ht := transport_increment (s := l) (t := b) (u := u)
    (P₀ := fieldTrial p n g z r w e) (C := d*a^28)
    (sub_nonneg.mp hd.1) hm hc h.red.red.2.2.2.2.2.2.1 (by
      intro θ hθ
      have hs : θ/e ∈ Icc s r.t := ⟨(le_div_iff₀' he).mpr hθ.1,(div_le_iff₀' he).mpr hθ.2⟩
      exact ⟨_,h.field_derivative hP hs,h.heat_force hz hs
        ⟨sub_nonneg.mpr hθ.2,(sub_le_sub_left hθ.1 _).trans hd.2⟩⟩)
    (by rw [h₁]; exact h₀ : ‖u l-z.v-v₀‖ ≤ fieldEnvelope K (envelope K C)*e*a^6) hv
  rw [h₁,h₂] at ht
  exact ht.trans (increment_size h.powers h.estimates.coeff.pos hz.pos hd.1 hf d)

end FoldExit.Inner
