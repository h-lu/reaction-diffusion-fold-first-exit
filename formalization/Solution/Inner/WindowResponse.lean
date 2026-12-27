module

public import Solution.Inner.ResponseEstimate

@[expose] public section

/-! # The actual fast source at entry and after relaxation -/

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

def responseCost {b : ℝ} (S : StripData ip D b) (J : LagRates) (ρ M K : ℝ)
    (H : SpatialWindow ip) (A : OperatorWindow ip) :=
  stepCost A K S.Y*frameSize S J ρ M H A + A.Fbound*relaxCost S J ρ M K H A

lemma Window.step (h : Window S J q₀ n e x z r H A a M) (hs : allowed z r e a s)
    (U : SurfaceBounds ip.rp.fc C) (h₁ : A.Fbound*max 1 S.Y+readoutCost A M ≤ K)
    (h₂ : responseCost S J B.ρ M C H A ≤ K) (y : ℝ) :
    let g := buildChart ip.rp.fc n
    let t := fastTime z e s
    (y = 1 ∨ (y = a^15 ∧ -length a/2 ≤ s ∧ confined a (scaledMean g z r e) s)) →
    |avg (reactionStep p n g e (r.u t) (r.v t)) -
      readout p n g z (stableValue ip.rp.fc n z)| ≤ K*y := by
  intro g t hy
  obtain ⟨V,q,_⟩ := h.actual (h.near hs)
  rcases hy with rfl|⟨rfl,ht,hu⟩
  · rw [mul_one]
    exact (abs_sub _ _).trans ((add_le_add (q.step_bound A)
      (h.red.readout_bound A (h.uniform.terminal h.red h.hb.1))).trans h₁)
  have hq : CloseFrame ip n z (critical g z) e (r.u t) (r.v t) V S.Y
      (frameSize S J B.ρ M H A*a^15) :=
    ⟨q,Frame.contact h.red,h.frame_size.1,
      h.distance hs (hu s (right_mem_Icc.mpr (abs_le.mp hs.1).1)),
      (h.diffusion (h.near hs) h.uniform q).trans h.frame_size.2⟩
  exact (hq.read U A (h.relaxed hs U ht hu)).trans
    (le_trans (le_of_eq (by unfold responseCost; ring))
      (mul_le_mul_of_nonneg_right h₂ (pow_nonneg h.powers.pos.le 15)))

end FoldExit.Inner
