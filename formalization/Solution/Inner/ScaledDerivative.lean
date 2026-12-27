module

public import Solution.Inner.WindowFamily

public section

/-! # Mean equation on the unshifted clock, including the observed endpoint -/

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

lemma Window.mean_deriv (h : Window S J q₀ n e x z r H A a M) (hs : allowed z r e a s) :
    let t := fastTime z e s
    HasDerivAt (fun y => avg (r.u y)) (avg (F p n e (r.u t) (r.v t))) t := by
  obtain ⟨T,hT,hc,hu,hv⟩ := h.stopped.extend
  exact hasDerivAt_avg_mild zero_le_one hu
    (fast_continuous ip.rp.fc.fb.hL n hu.2.1 hv.2.1 hc)
    ⟨(h.toLate.time (h.near hs)).2,hs.2.trans_lt hT⟩

lemma Window.scaled_deriv (h : Window S J q₀ n e x z r H A a M) (hs : allowed z r e a s) :
    let g := buildChart ip.rp.fc n
    let t := fastTime z e s
    HasDerivAt (scaledMean g z r e)
      ((speed p n g (avg (r.u t)) (r.v t) + e*avg (reactionStep p n g e (r.u t) (r.v t))) /
        η e^2) s := by
  intro g t
  have hd := (h.mean_deriv hs).comp s (fastTime_deriv z h.he.1 s)
  refine ((hd.sub_const (critical g z)).div_const (η e)).congr_deriv ?_
  rw [← reaction_eq h.he.1]
  dsimp only [t]
  ring

lemma scaled_mean_eq {g : Chart} (he : 0 < e) :
    critical g z + η e * scaledMean g z r e s = avg (r.u (fastTime z e s)) := by
  rw [scaledMean,mul_div_cancel₀ _ (eta_positive he).ne',add_sub_cancel]

lemma Window.mean_taylor (h : Window S J q₀ n e x z r H A a M) (hs : allowed z r e a s)
    (U : VelocityBounds ip.rp.fc C) :
    let g := buildChart ip.rp.fc n
    let t := fastTime z e s
    let b := η e * scaledMean g z r e s
    let w := r.v t - z.v
    |speed p n g (avg (r.u t)) (r.v t) - κ p n g z*b^2 - cubic p n g z*b^3 -
      Av p n g z w - b * mixed ip.rp.fc n z w| ≤ C*(b^4+b^2*‖w‖+‖w‖^2) := by
  intro g t b w
  obtain ⟨V,hv,_⟩ := h.actual (h.near hs)
  have ha : critical g z+b = avg (r.u t) := scaled_mean_eq h.he.1
  have hw : z.v+w = r.v t := add_sub_cancel _ _
  have ht := h.point.taylor (r := b) (w := w) U
    (by rw [ha]; exact (domain_iff.mp hv.path).1)
    (by rw [hw]; exact (domain_iff.mp hv.path).2)
  dsimp only at ht
  rw [ha,hw] at ht
  exact ht

end FoldExit.Inner
