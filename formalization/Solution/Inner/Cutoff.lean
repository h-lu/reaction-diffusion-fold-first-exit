module

public import Solution.Inner.PolePassage

@[expose] public section

/-! # Placement of the cutoff on the Airy and physical clocks -/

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

def poleCut (q : ScalarData) (a : ℝ) := q.pole-a^16

lemma poleCut_bounds {q : ScalarData} (u : q.bounded K) (h : Scale e a)
    (hr : radius ≤ length a) :
    -64 ≤ poleCut q a ∧ poleCut q a ≤ length a := by
  have hp : 0 < q.pole := u.delay
  unfold poleCut
  exact ⟨by linarith only [hp,pow_le_one₀ h.pos.le h.unit (n := 16)],
    by linarith only [pole_radius u,hr,pow_nonneg h.pos.le 16]⟩

lemma full_length (R : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), R ≤ length (unitOf e) := by
  filter_upwards [scale_eventually,small_power R (by decide : 0 < 4) one_pos] with e h h₁
  rw [length,← one_div,le_div_iff₀ (pow_pos h.pos 4)]
  exact h₁.le

lemma Window.below (h : Window S J q₀ n e x z r H A a M) (hρ : a^15 < B.ρ/2)
    (hu : |scaledMean (buildChart ip.rp.fc n) z r e s| ≤ (a^17)⁻¹) :
    avg (r.u (fastTime z e s)) < B.ρ := by
  let g := buildChart ip.rp.fc n
  have ha := h.powers.pos
  have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu)
    (eta_positive h.he.1).le
  rw [show η e*(a^17)⁻¹=a^15 by rw [h.powers.eta]; field_simp] at h₁
  rw [← scaled_mean_eq (g := g) h.he.1]
  unfold g
  linarith only [h₁,hρ,h.hρ,(abs_le.mp h.location).2]

end FoldExit.Inner
