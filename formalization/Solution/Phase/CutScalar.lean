module

public import Solution.Phase.ErrorLimit

public section

/-! # Damping of the corrected mean up to the left endpoint of the inner interval -/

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

lemma scalar_cont (P : Slab h a ε r q δ s T) (σ : ℝ) :
    ContinuousOn (scalar r q δ σ) (Icc s T) := continuousOn_const.mul P.coords.1

lemma scalar_small (P : Climb d r q z₀ M K ε (A*σ) δ (τ/ε) T) (hs : 0 < σ)
    (ht : t ∈ Icc (τ/ε) (cutAt z₀ ε M)) :
    |scalar r q δ σ t| ≤ B₀.widthX*(d.cost*A/root z₀.T ε t) := by
  have hx := (P.before ht).1.2 t (right_mem_Icc.mpr ht.1)
  rw [scalar,abs_mul,abs_of_pos (inv_pos.mpr hs),← div_eq_inv_mul,div_le_iff₀ hs]
  exact ((ax_le _ _ _ _).trans hx.1).trans_eq (by ring)

lemma damp_cut (P : Climb d r q z₀ M K ε (A*σ) δ (τ/ε) T) (hs : 0 < σ)
    (ht : t ∈ Icc (τ/ε) (cutAt z₀ ε M)) (hc : 0 < C)
    (hi : η ε*|scalar r q δ σ t| < C)
    (hd : ∀ u ∈ Icc t T, |slopeError ip r q δ σ u| < dampingRate B.b*C) :
    η ε*|scalar r q δ σ (cutAt z₀ ε M)| < C := by
  have he := P.slab.eps
  have hp := eta_positive he
  rw [mul_comm,← lt_div_iff₀ hp] at hi ⊢
  have hu := Icc_subset_Icc ht.1 P.cut.2
  refine abs_barrier ht.2 ((scalar_cont P.slab σ).mono hu) hi ?_
  intro u hx _
  have hj := P.slab.first _ (hu (Ioc_subset_Icc_self hx))
  obtain ⟨_,Q⟩ := P.orbit
  have h₀ := (div_pos B₀.level.1 he).trans_le ((div_le_iff₀' he).mpr hj.late)
  have hr := (cut_identity z₀ he M).ge.trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hx.2 he.le) _)
  have hg := damping B₀.rates Q B₀.level.1 P.outer.large ⟨h₀,hj.clock.2⟩ hj.late hr
  have hh := (P.outer.range Q hj.clock.1 hr).rad.1
  have hx' := hu (Ioc_subset_Icc_self hx)
  refine ⟨_,-slopeAt ip r u,(scaled_mean P hs hx').1,?_⟩
  rw [neg_mul,← sub_eq_add_neg]
  refine (hd _ ⟨hx.1.le,hx'.2⟩).trans_le ?_
  have hm : dampingRate B.b*η ε ≤ -slopeAt ip r u :=
    (mul_le_mul_of_nonneg_left hh (Transport.damping_pos h.H.hb.1).le).trans
      (by linarith only [hg])
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hm (div_pos hc hp).le)
  field_simp

end FoldExit.Phase
