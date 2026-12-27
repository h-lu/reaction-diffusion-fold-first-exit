module

public import Solution.Inner.DepartureValues

@[expose] public section

/-! # The observed interval on the original fast time axis -/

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

def observedTime (z : Contact) (r : Run) (e a t : ℝ) :=
  ∃ s, allowed z r e a s ∧ fastTime z e s = t

lemma observedTime.between (h : observedTime z r e a s) (he : 0 < e)
    (ht : t ∈ Icc s (fastTime z e (length a))) (hr : t ≤ r.t) :
    observedTime z r e a t := by
  obtain ⟨u,hu,rfl⟩ := h
  have h₁ := (abs_le.mp hu.1).2
  have h₂ : ContinuousOn (fastTime z e) (Icc u (length a)) := fun y _ =>
    (fastTime_deriv z he y).continuousAt.continuousWithinAt
  obtain ⟨v,hv,h₃⟩ := intermediate_value_Icc h₁ h₂ ht
  exact ⟨v,⟨abs_le.mpr ⟨(abs_le.mp hu.1).1.trans hv.1,hv.2⟩,h₃.trans_le hr⟩,h₃⟩

lemma observedTime.endpoints (h : observedTime z r e a s) (he : 0 < e) :
    s ≤ r.t ∧ s ≤ fastTime z e (length a) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨hu.2,(fastTime_monotone z he).monotone (abs_le.mp hu.1).2⟩

lemma observedTime.interval (h : observedTime z r e a s) (he : 0 < e)
    (ht : observedTime z r e a t) {y : ℝ} (hy : y ∈ Icc s t) :
    observedTime z r e a y := by
  obtain ⟨h₁,h₂⟩ := ht.endpoints he
  exact h.between he ⟨hy.1,hy.2.trans h₂⟩ (hy.2.trans h₁)

lemma Window.physical_data (h : Window S J q₀ n e x z r H A a M)
    (ht : observedTime z r e a t) :
    let g := buildChart ip.rp.fc n
    nearby e z r t ∧ e*t < 2*B.b ∧ avg (r.u t) ≤ B.ρ ∧ Frame ip n z (avg (r.u t)) ∧
      ‖r.v t-z.v‖ ≤ slowSize S J B.ρ M A*a^60 ∧
      HasDerivAt (offset g z r) (avg (F p n e (r.u t) (r.v t))) t := by
  obtain ⟨s,hs,rfl⟩ := ht
  have hb := h.powers.before_cap hs.1 h.cap h.dist h.hb.1
  refine ⟨h.near hs,hb,?_,h.currentFrame hs,h.slow_bound hs,
    (h.mean_deriv hs).sub_const _⟩
  rcases hs.2.eq_or_lt with ht|ht
  · exact (h.cap_hit h.powers hs.1 h.cap h.dist ht).le
  exact (h.stopped.prior _ ⟨(h.physical hs).1,ht⟩).le

lemma Departure.observed (h : Departure S J q₀ n e x z r H A a M w K C L R) :
    observedTime z r e a (cutTime (ScalarData.ofContact ip.rp.fc n z w) z e a) :=
  ⟨_,h.observation,rfl⟩

end FoldExit.Inner
