module

public import Solution.Inner.ScalarContact

public section

/-! # Fast mean equation with the response separated out -/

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

theorem Window.mean_error (h : Window S J q₀ n e x z r H A a M)
    (U : VelocityBounds ip.rp.fc C) (hs : allowed z r e a s) {P y : ℝ} (hw : ‖w‖ ≤ P)
    (h₀ : C ≤ K) (h₁ : C*slowSize S J B.ρ M A ≤ K)
    (h₂ : C*(slowSize S J B.ρ M A)^2 ≤ K)
    (h₃ : C*(1+P+A.Gbound*(5/4)) ≤ K) :
    let q := ScalarData.ofContact ip.rp.fc n z w
    let g := buildChart ip.rp.fc n
    let t := fastTime z e s
    let u := scaledMean g z r e
    let δ := fieldError p n g z w r e
    q.bounded K → |q.logTerm e s| ≤ (a^10)⁻¹ → δ s ≤ 1 →
    |avg (reactionStep p n g e (r.u t) (r.v t))-q.χ| ≤ K*y →
    |q.discrepancy e u s| ≤ K*meanRemainder q a s (u s) (δ s) y := by
  intro q g t u δ hq hl hd ht
  let v := r.v t-z.v
  let F := speed p n g (avg (r.u t)) (r.v t)
  let B₁ := mixed ip.rp.fc n z
  let A₁ := Av p n g z
  have hv : δ s = ‖v-((η e^2*s) • z.V+e • (w+q.logTerm e s • psi p n g z))‖/e :=
    fieldError_eq (ip := ip) h.he.1
  obtain ⟨_,_,hA,hB,_⟩ := h.point.constants U
  apply account_mean (A := A₁ v) (B := B₁ v) (F := F) q hq h.he.1 (h.scaled_deriv hs).deriv
  · exact (h.mean_taylor hs U).trans (h.powers.taylor (zero_le_one.trans U.one)
      ⟨norm_nonneg _,h.slow_bound hs⟩ h₀ h₁ h₂)
  · exact mixed_trial h.powers hl hw h.psi_bound (hv ▸ hd) B₁ hB h₃ (u s)
  · rw [hv]
    exact linear_trial A₁ h.he.1 (hA.trans h₀)
  exact ht

lemma Window.mean_regular (h : Window S J q₀ n e x z r H A a M)
    (hs : allowed z r e a s) :
    DifferentiableAt ℝ (scaledMean (buildChart ip.rp.fc n) z r e) s :=
  (h.scaled_deriv hs).differentiableAt

end FoldExit.Inner
