module

public import Solution.RegularArc.RestartScale

public section

/-! # Comparison of a perturbed mild orbit with a linear evolution -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.RegularArc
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
open FoldExit.Phase
variable {hS : S ∈ Ioo τ (contact p 0 m x).T}

variable {D₁ : ℝ → X →L[ℝ] X}

lemma compare_linear (ht : τ ≤ S) (hL : 0 < L)
    (hD : ContinuousOn D₁ (Icc τ S)) (hb : ∀ t ∈ Icc τ S, ‖D₁ t‖ ≤ L)
    (hf : ContinuousOn f (Icc τ S))
    (hu : mild p 0 1 τ (Icc τ S) u f U)
    (hv : mild p 0 1 τ (Icc τ S) v (fun t => D₁ t (V t)) V) :
    ‖U S - V S‖ ≤ Real.exp (L*(S-τ))*‖u-v‖ +
      ∫ t in τ..S, Real.exp (L*(S-t))*‖f t - D₁ t (U t)‖ := by
  have hm := mild_difference zero_le_one hu hv
  have hc := hm.2.1.norm
  have hg := (hf.sub (hD.clm_apply hu.2.1)).norm
  refine gronwall_forcing_exp ht hL hc hg ?_ S (right_mem_Icc.mpr ht)
  intro t hx
  have hi : Icc τ t ⊆ Icc τ S := Icc_subset_Icc_right hx.2
  have h₁ := (hg.mono hi).intervalIntegrable_of_Icc (μ:=volume) hx.1
  have h₂ := (hc.mono hi).intervalIntegrable_of_Icc (μ:=volume) hx.1
  change ‖U t - V t‖ ≤ _
  rw [add_assoc,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add h₁
    (h₂.const_mul L)]
  change ‖(fun z => U z-V z) t‖ ≤ _
  rw [(hm.2.2 t hx).2.2]
  refine (norm_add_le _ _).trans (add_le_add
    (norm_heat_le _ (mul_nonneg zero_le_one (sub_nonneg.mpr hx.1)) _) ?_)
  refine intervalIntegral.norm_integral_le_of_norm_le hx.1 (ae_of_all _ ?_) (h₁.add (h₂.const_mul L))
  intro y hy
  refine (norm_heat_le _ (mul_nonneg zero_le_one (sub_nonneg.mpr hy.2)) _).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ (D₁ y (U y)) _).trans (add_le_add le_rfl ?_))
  rw [← map_sub]
  exact ((D₁ y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hb _ (hi ⟨hy.1.le,hy.2⟩)) (norm_nonneg _))

end FoldExit.RegularArc
