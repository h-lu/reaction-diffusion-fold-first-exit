module

public import Solution.Inner.Cutoff

@[expose] public section

/-! # The first hit cannot preempt the cutoff -/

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

theorem Window.continue_cut (h : Window S J q₀ n e x z r H A a M)
    (floor : radius ≤ length a) (hρ : a^15 < B.ρ/2)
    {q : ScalarData} (u : q.bounded K) (l : PoleRange a K C) (p₀ : PoleControl q C)
    {δ : ℝ → ℝ} (hc : ∀ t, allowed z r e a t → t ≤ poleCut q a →
      Comparison q e a K t (scaledMean (buildChart ip.rp.fc n) z r e) δ) :
    fastTime z e (poleCut q a) < r.t := by
  obtain ⟨hx,hx'⟩ := poleCut_bounds u h.powers floor
  have h₀ : -length a ≤ poleCut q a := by linarith only [l.long,hx]
  by_contra! hx₀
  have hv : ContinuousOn (fastTime z e) (Icc (-length a) (poleCut q a)) :=
    fun y _ => (fastTime_deriv z h.he.1 y).continuousAt.continuousWithinAt
  obtain ⟨s,hs,ht⟩ := intermediate_value_Icc h₀ hv
    (show r.t ∈ Icc _ _ from ⟨h.init_time.2,hx₀⟩)
  have ha : allowed z r e a s := ⟨abs_le.mpr ⟨hs.1,hs.2.trans hx'⟩,ht.le⟩
  have hh := h.cap_hit h.powers ha.1 h.cap h.dist ht
  exact (h.below hρ ((hc s ha hs.2).confine l p₀ s (right_mem_Icc.mpr hs.1))).ne hh

structure Arrival (S : StripData ip D B.b) (J : LagRates) (q₀ : ℝ) (n : ℕ) (e : ℝ)
    (x : Input) (z : Contact) (r : Run) (H : SpatialWindow ip) (A : OperatorWindow ip)
    (a M : ℝ) (w : X) (K C : ℝ) : Prop extends Window S J q₀ n e x z r H A a M where
  range : PoleRange a K C
  control : PoleControl (ScalarData.ofContact ip.rp.fc n z w) C
  reached : fastTime z e (poleCut (ScalarData.ofContact ip.rp.fc n z w) a) < r.t
  observation : allowed z r e a (poleCut (ScalarData.ofContact ip.rp.fc n z w) a)
  estimates : let g := buildChart ip.rp.fc n
    let q := ScalarData.ofContact ip.rp.fc n z w
    Comparison q e a K (poleCut q a) (scaledMean g z r e) (fieldError p n g z w r e)

end FoldExit.Inner
