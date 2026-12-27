module

public import Solution.Inner.OrbitClock

@[expose] public section

/-! # Closeness in the backward time measured from the section -/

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
variable {o : ℝ → ℝ} {Q : ℝ}

def orbitCost (K N l : ℝ) := 3*N*travelCost K l

lemma Flight.orbit_distance (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (ho : Orbit p n (buildChart ip.rp.fc n) z B o)
    (ht : t ∈ Icc (flightStart ip n z w e a) r.t) :
    |avg (r.u t)-o (t-r.t)| ≤ orbitCost K N (flightCost S J B.ρ M A U)*a^12 := by
  let g := buildChart ip.rp.fc n
  have hs := sub_nonpos.mpr ht.2
  have hf := h.frozen hP
  have hv := hf.inverse h.gap.2 (h.active ht).1 (ho.gap hs)
  rw [offset,sub_sub_sub_cancel_right] at hv
  refine hv.trans ?_
  have hc := ho.clock hf hs
  have hh := h.clock hP 0 ht
  simp only [timeValue,offset,zero_add] at hh
  rw [← hc,sub_sub_sub_cancel_right] at hh
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ 3*N by have := h.rates.one; linarith)).trans_eq
    (by unfold orbitCost; ring)

lemma Flight.upper (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (ht : t ∈ Icc (flightStart ip n z w e a) r.t) :
    let g := buildChart ip.rp.fc n
    deriv (offset g z r) t ≤ 4*N*offset g z r t^2 := by
  intro g
  have hf := (h.frozen hP).upper h.gap.2 (h.active ht).1
  obtain ⟨ho,hb,_⟩ := h.segment ht
  have hv := (abs_le.mp ((h.flight_error h.surface ho).trans
    (h.limits.cost h.powers.pos h.estimates.coeff.pos hb.1.le))).2
  unfold g
  linarith only [hv,hf,mul_le_mul_of_nonneg_right h.rates.one
    (sq_nonneg (offset (buildChart ip.rp.fc n) z r t)),sq_nonneg (offset (buildChart ip.rp.fc n) z r t)]

end FoldExit.Inner
