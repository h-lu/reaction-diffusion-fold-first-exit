module

public import Solution.Phase.TerminalFilter

@[expose] public section

/-! # An order η tracking estimate uniform to the edge of the incoming interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Phase
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}

lemma ratio_bound (he : 0 < ε) (hM : 1 ≤ M) (hr : M*η ε^2 ≤ R) (hR : R ≤ 1) :
    ε/R ≤ η ε ∧ ε*(1+|Real.log R|) ≤ 2*η ε := by
  have hp := eta_positive he
  have h₁ := (le_mul_of_one_le_left (sq_nonneg _) hM).trans hr
  have h₂ := (sq_pos_of_pos hp).trans_le h₁
  have h₃ : ε/R ≤ η ε := (div_le_iff₀ h₂).mpr (by
    exact (eta_cube he).symm.le.trans (by
      rw [show η ε^3 = η ε*η ε^2 by ring]
      exact mul_le_mul_of_nonneg_left h₁ hp.le))
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr h₂)
  rw [Real.log_inv] at hh
  rw [abs_of_nonpos (Real.log_nonpos h₂.le hR)]
  refine ⟨h₃,?_⟩
  have hf : 1 + -Real.log R ≤ R⁻¹ := by linarith only [hh]
  refine (mul_le_mul_of_nonneg_left hf he.le).trans ?_
  rw [← div_eq_mul_inv]
  linarith only [h₃,hp]

def trackCost (h : Setup ip B m E b θ I) (a : ℝ) :=
  trackBound h.S (lagData h) B.ρ*((Real.sqrt B.b*a)⁻¹+2)

lemma entry_estimate (Q : Entry h.S h.J h.q₀ 0 ε x z₀ r)
    (ha : 0 < a) (hM : thresholdAt h a C ≤ M) (ht : a ≤ ε*t)
    (hr : M*η ε^2 ≤ z₀.T-ε*t) :
    let v := r.v t
    ε*t ∈ Icc 0 z₀.T ∧ onLower p 0 (chart ip) v ∧
      ‖v-z₀.path (ε*t)‖ ≤ trackCost h a*η ε ∧
      ‖r.u t-(chart ip).lower v‖ ≤ trackCost h a*η ε := by
  intro v
  have h₀ := ha.le.trans ht
  have hd : ε*t ∈ Icc 0 (z₀.T-M*η ε^2) := ⟨h₀,by linarith only [hr]⟩
  have he := Q.he.1
  have hx := Q.tracking (lagData h) ((le_max_left _ _).trans hM) hd
  dsimp only at hx
  rw [mul_div_cancel_left₀ _ he.ne'] at hx
  obtain ⟨_,hon,_,hu,hv⟩ := hx
  have hm := (threshold_ge h a C).trans hM
  have hp := eta_positive he
  have h₁ := (mul_pos (one_pos.trans_le hm) (sq_pos_of_pos hp)).trans_le hr
  have h₂ := (sub_le_self _ h₀).trans Q.time
  obtain ⟨h₃,h₄⟩ := ratio_bound he hm hr h₂
  have hk := (trackBound_pos h.S (lagData h) B.ρ).le
  have hn := inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg B.b) ha.le)
  have hε := (le_div_self he.le h₁ h₂).trans h₃
  have hf := (exponential_entry Q.hb.1 ha he ht).trans (mul_le_mul_of_nonneg_left hε hn)
  refine ⟨⟨h₀,(sub_pos.mp h₁).le⟩,hon,?_,?_⟩
  · rw [trackCost,mul_assoc]
    rw [mul_assoc] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (h₄.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hn) hp.le)) hk)
  rw [trackCost,mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left
    (by linarith only [h₃,hf,hp]) hk)

end FoldExit.Phase
