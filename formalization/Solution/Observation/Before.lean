module

public import Solution.Observation.Omitted
public import Solution.Inner.FlightFamily

public section

/-! # Mean strictly separated from the section before the final increasing interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Observation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
    {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
    {R σ L U N : ℝ} {g : Chart} {m : Family} {E : ℝ}

lemma strip_mean (h : Entry S J q₀ n e x z r) (ht : t ∈ Icc 0 r.t)
    (hs : e*t ≤ B.b/2) : avg (r.u t) ≤ 3*B.ρ/4 := by
  obtain ⟨hon,_,hfast,_⟩ := h.strip ht hs
  have h₀ := lag_by_distance ip n (r.u t) (r.v t)
    ((h.stopped.small _ ht).2.trans_le (S.hRD.trans D.hinc))
  have he : Real.exp (-Real.sqrt B.b*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Real.sqrt_nonneg _)) ht.1)
  have hu := (abs_le.mp h₀).2.trans hfast
  have hp := h.hρ
  linarith only [hu,h.low ht hon,mul_le_of_le_one_left (by positivity : 0 ≤ B.ρ/4) he,h.hW]

lemma tracked_mean (h : Entry S J q₀ n e x z r) (ht : t ∈ Icc 0 r.t)
    (hs : trackingCut S J B.ρ*η e^2 ≤ z.T-e*t) : avg (r.u t) ≤ 3*B.ρ/4 := by
  by_cases he : e*t ≤ B.b/2
  · exact strip_mean h ht he
  let C := lagConstants ip D J S.hI.le S.hY.le
  have hj := h.join ht.2 (by linarith only [he,h.hb.1])
  have hm : C.M ≤ trackingCut S J B.ρ := le_max_left _ _
  have hk : 4*C.K/B.ρ ≤ trackingCut S J B.ρ := le_max_right _ _
  obtain ⟨hp,hscale⟩ := overlap_scale h.he.1 (C.hM.trans hm) hs
  obtain ⟨_,_,hlag,_,hon,_⟩ := hj.tracking C h.tube
    ((mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans hs) t (right_mem_Icc.mpr hj.hst)
  have h₁ : z.T-e*t ≤ 1 := (sub_le_self _ (mul_nonneg h.he.1.le ht.1)).trans h.time
  have h₂ := hscale.trans (mul_le_of_le_one_right hp.le (Real.sqrt_le_one.mpr h₁))
  have h₃ := (div_le_iff₀ h.hρ).mp hk
  have h₄ : C.K*e/(z.T-e*t) ≤ B.ρ/4 := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h₃ h.he.1.le,mul_le_mul_of_nonneg_right h₂ h.hρ.le]
  have h₅ := (abs_lt.mp (hlag.trans_le h₄)).2
  unfold lag at h₅
  linarith only [h₅,h.low ht hon,h.hρ]

lemma prior_mean (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (ha : a^15 ≤ B.ρ/2) (ht : t ∈ Icc 0 (cutTime (ScalarData.ofContact ip.rp.fc n z w) z e a)) :
    avg (r.u t) ≤ 3*B.ρ/4 := by
  let q := ScalarData.ofContact ip.rp.fc n z w
  let g := buildChart ip.rp.fc n
  rcases le_total t (fastTime z e (-length a)) with he|he
  · apply tracked_mean h.toEntry ⟨ht.1,ht.2.trans h.reached.le⟩
    have hm : trackingCut S J B.ρ ≤ length a := by
      rw [length,← one_div,le_div_iff₀ (pow_pos h.powers.pos 4)]
      exact h.cutoff
    have ht' := (le_div_iff₀ h.he.1).mp he
    unfold slowTime at ht'
    linarith only [ht',mul_le_mul_of_nonneg_right hm (sq_nonneg (η e))]
  have hv : ContinuousOn (fastTime z e) (Icc (-length a) (poleCut q a)) :=
    fun y _ => (fastTime_deriv z h.he.1 y).continuousAt.continuousWithinAt
  obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc h.estimates.start hv
    (show t ∈ Icc _ _ from ⟨he,ht.2⟩)
  have hu := h.estimates.confine h.range h.control s hs
  have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) (eta_positive h.he.1).le
  have hp := h.powers.pos
  rw [show η e*(a^17)⁻¹=a^15 by rw [h.powers.eta]; field_simp] at h₁
  rw [← scaled_mean_eq (g:=g) h.he.1]
  unfold g
  linarith only [h₁,ha,(abs_le.mp h.location).2]

end FoldExit.Observation
