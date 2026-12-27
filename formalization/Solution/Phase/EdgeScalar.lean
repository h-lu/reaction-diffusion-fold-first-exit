module

public import Solution.Phase.CutScalar

@[expose] public section

/-! # Finite growth of the corrected mean on a bounded inner time interval -/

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
variable {N : ι → ℕ} {uT : ι → ℝ}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}

def envelope (K ε C c t : ℝ) := C/η ε*Real.exp ((K+1)*(η ε*(t-c)))

lemma envelope_deriv (K ε C c t : ℝ) :
    HasDerivAt (envelope K ε C c) ((K+1)*η ε * envelope K ε C c t) t :=
  ((((((hasDerivAt_id' t).sub_const c).const_mul (η ε)).const_mul (K+1)).exp).const_mul
    (C/η ε)).congr_deriv (by unfold envelope;ring)

lemma inner_scalar (P : Climb d r q z₀ M K ε (A*σ) δ (τ/ε) T) (hs : 0 < σ)
    (hc : 0 < C) (hi : η ε*|scalar r q δ σ (cutAt z₀ ε M)| < C)
    (hd : ∀ u ∈ Icc (cutAt z₀ ε M) T, |slopeError ip r q δ σ u| < C) :
    η ε*|scalar r q δ σ T| < C*Real.exp ((K+1)*K) := by
  let c := cutAt z₀ ε M
  have he := P.slab.eps
  have hp := eta_positive he
  have hk := P.inner.pos
  have hh : |scalar r q δ σ T| < envelope K ε C c T := by
    have hf := (scalar_cont P.slab σ).mono (Icc_subset_Icc_left P.cut.1)
    have hg : ContinuousOn (envelope K ε C c) (Icc c T) :=
      fun _ _ => (envelope_deriv _ _ _ _ _).continuousAt.continuousWithinAt
    have hz : |scalar r q δ σ c| < envelope K ε C c c := by
      simp only [envelope,sub_self,mul_zero,Real.exp_zero,mul_one]
      exact (lt_div_iff₀' hp).mpr hi
    by_contra! hn
    obtain ⟨u,hu,h₁,h₂⟩ := first_level P.cut.2 (hf.abs.sub hg) (B:=0)
      (sub_neg.mpr hz) (sub_nonneg.mpr hn)
    have hx := Ioc_subset_Icc_self hu
    have h₃ := (scaled_mean P hs ⟨P.cut.1.trans hx.1,hx.2⟩).1
    have h₄ : |scalar r q δ σ u| = envelope K ε C c u := sub_eq_zero.mp h₁
    have h₅ := hd _ hx
    refine h₄.not_lt (scalar_test hu.1 h₃ (envelope_deriv K ε C c u)
      (fun _ hy => sub_neg.mp (h₂ _ hy)) h₄.le (a₀:=slopeAt ip r u)
        (M:=|slopeError ip r q δ σ u|) le_rfl ?_)
    have ha : C/η ε ≤ envelope K ε C c u :=
      le_mul_of_one_le_right (div_pos hc hp).le (Real.one_le_exp_iff.mpr
        (mul_nonneg (by positivity) (mul_nonneg hp.le (sub_nonneg.mpr hu.1.le))))
    linarith only [mul_le_mul_of_nonneg_right (P.inner.slope u hx)
      ((div_pos hc hp).le.trans ha), (div_le_iff₀' hp).mp ha,h₅]
  refine (mul_lt_mul_of_pos_left hh hp).trans_le ?_
  rw [envelope,← mul_assoc,mul_div_cancel₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left P.inner.span (by positivity))) hc.le

end FoldExit.Phase
