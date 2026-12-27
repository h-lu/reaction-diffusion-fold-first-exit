module

public import Solution.Inner.WindowDistance

@[expose] public section

/-! # Relaxation to contact after half the overlap interval -/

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

lemma Scale.relax (h : Scale e a) (z : Contact) (hs : -length a/2 ≤ s) {c : ℝ} (hc : 0 < c) :
    Real.exp (-c*(fastTime z e s-fastTime z e (-length a))) ≤ 2/c*a^15 := by
  have ha : 1 ≤ length a := h.inv_order 4
  have ht : 1/2 ≤ η e*(fastTime z e s-fastTime z e (-length a)) := by
    rw [fastTime_eq z h.eps,fastTime_eq z h.eps,add_sub_add_left_eq_sub,← sub_div,
      mul_div_cancel₀ _ (eta_positive h.eps).ne']
    linarith only [ha,hs]
  refine le_trans (b := 2/c*η e) ?_ (mul_le_mul_of_nonneg_left
    (by rw [h.eta]; exact h.order (by decide)) (by positivity))
  rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c*(fastTime z e s-fastTime z e (-length a)))) (eta_positive h.eps).le,
    mul_le_mul_of_nonneg_left ht hc.le,eta_positive h.eps]

def relaxCost {b : ℝ} (S : StripData ip D b) (J : LagRates) (ρ M K : ℝ)
    (H : SpatialWindow ip) (A : OperatorWindow ip) :=
  2/(μ p 1/2)*(S.Y+stableCost A M)+normalCost A K S.Y M*frameSize S J ρ M H A/(μ p 1/2)

lemma Window.relaxed (h : Window S J q₀ n e x z r H A a M) (hs : allowed z r e a s)
    (U : SurfaceBounds ip.rp.fc K) (ht : -length a/2 ≤ s)
    (hu : confined a (scaledMean (buildChart ip.rp.fc n) z r e) s) :
    let g := buildChart ip.rp.fc n
    ‖normalPath g r e (fastTime z e s)-stableValue ip.rp.fc n z‖ ≤
      relaxCost S J B.ρ M K H A * a^15 := by
  intro g
  have hst := (abs_le.mp hs.1).1
  have hc := half_pos (mu_pos ip.rp.fc.fb.hL one_pos)
  have hd := (norm_nonneg _).trans (h.red.stable_bound A (h.uniform.terminal h.red h.hb.1))
  have hw := h.relaxation h.uniform U (h.near h.init_time) (h.near hs)
    ((fastTime_monotone z h.he.1).monotone hst) h.frame_size.1 h.frame_size.2
  have hf := hw (by
    intro t hy
    have hv : ContinuousOn (fastTime z e) (Icc (-length a) s) :=
      fun u _ => (fastTime_deriv z h.he.1 u).continuousAt.continuousWithinAt
    obtain ⟨u,huc,rfl⟩ := intermediate_value_Icc hst hv hy
    exact h.distance (h.interval hs huc) (hu u huc))
  exact hf.trans ((add_le_add (mul_le_mul_of_nonneg_right (h.powers.relax z ht hc)
    (add_nonneg S.hY.le hd)) le_rfl).trans_eq (by unfold relaxCost; ring))

end FoldExit.Inner
