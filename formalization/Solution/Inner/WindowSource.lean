module

public import Solution.Inner.TrialSource

@[expose] public section

/-! # Integrated slow discrepancy on the inner clock, pointwise forcing -/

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

def actualG (p : Model) (n : ℕ) (r : Run) (e θ : ℝ) := G p n e (r.u (θ/e)) (r.v (θ/e))

lemma source_account {B L P R x y : ℝ} (u : Scale e a)
    (h₁ : 2*B+L ≤ K) (h₂ : P ≤ K) (h₃ : R ≤ K) :
    B*a^45 + B*a^45 + (L*a^45+P*(η e*x)^2+η e*|x-y| * R) ≤
      η e*(K*(a^13+a^32*x^2+|x-y|)) := by
  have ha := u.pos
  rw [u.eta]
  linarith only [mul_le_mul_of_nonneg_right h₁ (pow_nonneg ha.le 45),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ a^64*x^2 by positivity),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ a^32*|x-y| by positivity)]

lemma Window.field_force {L P : ℝ}
    (h : Window S J q₀ n e x z r H A a M) (hs : allowed z r e a s)
    (U : SurfaceBounds ip.rp.fc C) (hl : GraphRemainder ip L)
    (h₁ : 2*P+freezeCost S J B.ρ M C A ≤ K) (h₂ : sourceCost A L ≤ K)
    (h₃ : A.Gbound*(5/4) ≤ K) (w : X) :
    let g := buildChart ip.rp.fc n
    let q := ScalarData.ofContact ip.rp.fc n z w
    let t := fastTime z e s
    let u := scaledMean g z r e s
    2*(P*a^45) + ‖G p n e (r.u t) (r.v t)-slow p n g z.v-(η e*q.W s) • psi p n g z‖ ≤
      η e*(K*fieldRemainder q a s u) := by
  intro g q t u
  have ht := frozen_source h.red A h.chart hl (h.currentFrame hs)
  have hb : avg (r.u t)-critical g z = η e*u := (sub_eq_iff_eq_add'.mpr
    (scaled_mean_eq h.he.1).symm)
  dsimp only at ht
  rw [hb] at ht
  rw [two_mul]
  exact (add_le_add le_rfl (source_difference (j := q.W s) (eta_positive h.he.1) (h.frozen hs U)
    ht h.psi_bound)).trans (source_account h.powers h₁ h₂ h₃)

end FoldExit.Inner
