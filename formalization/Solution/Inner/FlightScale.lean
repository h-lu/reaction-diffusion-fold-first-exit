module

public import Solution.Inner.PassageTime

@[expose] public section

/-! # One smallness range for the physical flight -/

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

def floorGap (a K : ℝ) := a^16/(4*K)

structure FlightScale (a K N : ℝ) : Prop where
  error : 256*K^2*N*a^28 ≤ 1
  short : 32*K*a^16 < 1
  room : radius+1 ≤ length a

lemma flight_scale (K N : ℝ) : ∀ᶠ e in 𝓝[>] (0:ℝ), FlightScale (unitOf e) K N := by
  filter_upwards [small_power (256*K^2*N) (by decide : 0 < 28) one_pos,
    small_power (32*K) (by decide : 0 < 16) one_pos,full_length (radius+1)] with e h₁ h₂ h₃
  exact ⟨h₁.le,h₂,h₃⟩

lemma FlightScale.cost (h : FlightScale a K N) (ha : 0 < a) (hk : 0 < K)
    (hb : floorGap a K ≤ b) : N*a^60 ≤ b^2/16 := by
  have hp : 0 < floorGap a K := by unfold floorGap; positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le hb 2)
    (by norm_num : (0:ℝ) ≤ 16))
  unfold floorGap
  field_simp
  linarith only [h.error]

lemma FlightScale.room_time (h : FlightScale a K N) (u : q.bounded K) (ha : Scale e a) (z : Contact) :
    cutTime q z e a + 32*K/a^16 < fastTime z e (length a) := by
  have hp := ha.pos
  have hl : 32*K/a^16 < 1/η e := by
    rw [ha.eta]
    field_simp
    exact h.short
  rw [cutTime,fastTime_eq z ha.eps,fastTime_eq z ha.eps,poleCut]
  have hv : q.pole-a^16+1 ≤ length a := by
    linarith only [h.room,pole_radius u,pow_nonneg hp.le 16]
  have he := div_le_div_of_nonneg_right hv (eta_positive ha.eps).le
  rw [add_div] at he
  linarith only [hl,he]

structure Flight (S : StripData ip D B.b) (J : LagRates) (q₀ : ℝ) (n : ℕ) (e : ℝ)
    (x : Input) (z : Contact) (r : Run) (H : SpatialWindow ip) (A : OperatorWindow ip)
    (a M : ℝ) (w : X) (K C L R U N : ℝ) : Prop extends Departure S J q₀ n e x z r H A a M w K C L R where
  surface : SurfaceBounds ip.rp.fc U
  rates : VelocityBounds ip.rp.fc N
  section_small : smallSection N B.ρ
  limits : FlightScale a K (flightCost S J B.ρ M A U)

end FoldExit.Inner
