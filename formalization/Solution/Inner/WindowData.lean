module

public import Solution.Inner.ClockWindow
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # A common inner observation interval before the stopping time -/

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

structure Window (S : StripData ip D B.b) (J : LagRates) (q₀ : ℝ) (n : ℕ) (e : ℝ)
    (x : Input) (z : Contact) (r : Run) (H : SpatialWindow ip) (A : OperatorWindow ip)
    (a M : ℝ) : Prop extends Late S J q₀ n e x z r H A where
  uniform : UniformPath ip B.b M
  powers : Scale e a
  dist : a^60 ≤ B.b/2
  cutoff : trackingCut S J B.ρ*a^4 ≤ 1
  cap : z.T ≤ 9*B.b/8
  location : |critical (buildChart ip.rp.fc n) z| ≤ B.ρ/4
  point : FoldPoint ip.rp.fc n z

def allowed (z : Contact) (r : Run) (e a s : ℝ) :=
  |s| ≤ length a ∧ fastTime z e s ≤ r.t

lemma Window.init_time (h : Window S J q₀ n e x z r H A a M) :
    allowed z r e a (-length a) :=
  ⟨(abs_neg _).trans_le (abs_of_pos h.powers.long).le,
    (mean_overlap h.powers h.toEntry h.uniform h.dist h.cutoff).1.2⟩

lemma Window.interval (h : Window S J q₀ n e x z r H A a M) (ht : allowed z r e a t)
    (hs : s ∈ Icc (-length a) t) : allowed z r e a s :=
  ⟨abs_le.mpr ⟨hs.1,hs.2.trans (abs_le.mp ht.1).2⟩,
    ((fastTime_monotone z h.he.1).monotone hs.2).trans ht.2⟩

lemma Window.physical (h : Window S J q₀ n e x z r H A a M) (hs : allowed z r e a s) :
    fastTime z e s ∈ Icc 0 r.t :=
  ⟨(h.toLate.time (h.powers.in_window hs.1 hs.2)).2.le,hs.2⟩

lemma Window.small (h : Window S J q₀ n e x z r H A a M) (hs : allowed z r e a s) :
    let t := fastTime z e s
    |avg (r.u t)| < D.R ∧ ‖r.v t‖ < D.R := by
  intro t
  obtain ⟨hu,hv⟩ := h.stopped.small t (h.physical hs)
  exact ⟨(lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) _ 0).trans_lt
    (hu.trans_le S.hRD),hv.trans_le S.hRD⟩

lemma Window.currentFrame (h : Window S J q₀ n e x z r H A a M) (hs : allowed z r e a s) :
    Frame ip n z (avg (r.u (fastTime z e s))) := by
  have hp := (h.small hs).1
  have hv := h.red.path z.T (right_mem_Icc.mpr h.red.red.1.le)
  exact ⟨in_domain ip (hp.trans_le D.hinc) (hv.1.trans_le D.hinc),
    hv.1.trans_le D.hinc,D.graph n hp hv.1⟩

end FoldExit.Inner
