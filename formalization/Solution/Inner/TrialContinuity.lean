module

public import Solution.Inner.FieldTransfer

public section

/-! # Continuity of the normalized field error up to any observed pre-pole time -/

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

lemma Window.continuous_field (h : Window S J q₀ n e x z r H A a M) (ht : allowed z r e a t)
    (w : X) :
    let j := buildChart ip.rp.fc n
    let q := ScalarData.ofContact ip.rp.fc n z w
    q.bounded K → t < q.pole →
    ContinuousOn (fieldError p n j z w r e) (Icc (-length a) t) := by
  intro j q hq hp
  have he := h.he.1
  have hv : ContinuousOn (fun y => r.v (fastTime z e y)) (Icc (-length a) t) :=
    (h.stopped.mild le_rfl).2.2.1.comp
      (fun y _ => (fastTime_deriv z he y).continuousAt.continuousWithinAt)
        (fun _ hy => h.physical (h.interval ht hy))
  have hf : ContinuousOn (innerTrial p n j z w e) (Icc (-length a) t) := by
    intro y hy
    have hs : indexAt z e (slowTime z e y) < q.pole := by
      rw [index_slowTime z he]
      exact hy.2.trans_lt hp
    exact ((trial_deriv z w (psi p n j z) hq.kpos hq.npos he hs).continuousAt.comp
      (f := slowTime z e) (by unfold slowTime; fun_prop)).continuousWithinAt
  exact ((hv.sub continuousOn_const).sub hf).norm.div_const e

lemma Window.initial_error (h : Window S J q₀ n e x z r H A a M)
    (hK : meanCost S J B.ρ ≤ K) :
    let j := buildChart ip.rp.fc n
    let s := -length a
    |scaledMean j z r e s - W p n j z standardAiry s| ≤ K*a^10 :=
  (mean_overlap h.powers h.toEntry h.uniform h.dist h.cutoff).2.trans
    (mul_le_mul_of_nonneg_right hK (pow_nonneg h.powers.pos.le _))

lemma field_error_entry {g : Chart} (h : Scale e a) (hk : C ≤ K)
    (hw : ‖fieldDiscrepancy p n g z w r e (-length a)‖ ≤ C*e^(17/16:ℝ)) :
    fieldError p n g z w r e (-length a) ≤ K*a^6 := by
  rw [fieldError,div_le_iff₀ h.eps]
  rw [← h.precision] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_right hk
    (mul_nonneg h.eps.le (pow_nonneg h.pos.le 6))).trans_eq (by ring))

end FoldExit.Inner
