module

public import Solution.Inner.TrialDerivative

public section

/-! # From a scalar derivative bound to the slow field estimate -/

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

lemma Window.transfer {L P : ℝ}
    (h : Window S J q₀ n e x z r H A a M)
    (U : SurfaceBounds ip.rp.fc C) (hl : GraphRemainder ip L)
    (h₀ : 3*P ≤ K) (h₁ : 2*P+freezeCost S J B.ρ M C A ≤ K) (h₂ : sourceCost A L ≤ K)
    (h₃ : A.Gbound*(5/4) ≤ K)
    (heat : HeatBounds p z (psi p n (buildChart ip.rp.fc n) z) w a P)
    (ht : allowed z r e a t) (hs : s ∈ Icc (-length a) t) :
    let j := buildChart ip.rp.fc n
    let q := ScalarData.ofContact ip.rp.fc n z w
    let u := scaledMean j z r e
    let δ := fieldError p n j z w r e
    q.bounded K → t < q.pole → |q.logTerm e s| ≤ (a^10)⁻¹ →
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc s t) →
    (∀ y ∈ Ioo s t, |q.W y| ≤ (a^17)⁻¹ ∧ ∃ v, HasDerivAt g v y ∧
      K*fieldRemainder q a y (u y) ≤ v) →
    δ t ≤ δ s + K*a^9 + (g t-g s) := by
  intro j q u δ hq hp hx g hg hg'
  let l := slowTime z e s
  let b := slowTime z e t
  let ψ := psi p n j z
  let f := trialField q.k q.ν e z w ψ
  have he := h.he.1
  have hs' := h.interval ht hs
  obtain ⟨hm,hc,hb⟩ := h.slow_interval hs' ht hs.2
  have hy : ContinuousOn f (Icc l b) := fun θ hθ =>
    (trial_deriv z w ψ hq.kpos hq.npos he
      ((slow_Icc z he hθ).2.trans_lt hp)).continuousAt.continuousWithinAt
  have hv : ContinuousOn (lifted z e g) (Icc l b) :=
    (hg.comp (f := indexAt z e) (by unfold indexAt; fun_prop) (fun _ hθ =>
      slow_Icc z he hθ)).const_mul e
  have hf := transport_estimate (s := l) (t := b) (P := f) (h := lifted z e g)
    (sub_nonneg.mp hb.1) hm hc h.red.red.2.2.2.2.2.2.1 hy hv
  refine lifted_bound (z := z) he (hf ?_) ?_
  · intro θ hθ
    let y := indexAt z e θ
    have hm' : y ∈ Ioo s t := slow_Ioo z he hθ
    have ha := h.interval ht ⟨hs.1.trans hm'.1.le,hm'.2.le⟩
    obtain ⟨hw,v,hd,hr⟩ := hg' y hm'
    refine ⟨_,_,trial_deriv z w ψ hq.kpos hq.npos he (hm'.2.trans hp),
      lifted_deriv z he hd,heat.force h.powers
        ⟨sub_nonneg.mpr hθ.2.le,(sub_le_sub_left hθ.1.le _).trans hb.2⟩ hw ?_⟩
    have hforce := h.field_force ha U hl h₁ h₂ h₃ w
    have htime : fastTime z e y = θ/e := by rw [fastTime,show y = indexAt z e θ from rfl,slowTime_index z he]
    dsimp only at hforce
    rw [htime] at hforce
    exact hforce.trans (mul_le_mul_of_nonneg_left hr (eta_positive he).le)
  have ha := h.powers.clock z hs'.1
  rw [fastTime,mul_div_cancel₀ _ he.ne'] at ha
  have htrial : f l = (l-z.T) • z.V + e • (w+q.logTerm e s • ψ) := by
    unfold f l
    rw [trialField,index_slowTime z he]
    rfl
  rw [htrial]
  exact (heat.trial h.powers hb ha hx).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₀ (pow_nonneg h.powers.pos.le _)) he.le)

end FoldExit.Inner
