module

public import Solution.Shift.ShiftControl

public section

/-! # Cancellation on two clocks before escape -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Shift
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
open FoldExit.RegularArc
variable {ρ' τ' : ℝ} {R₁ : Linearized W (down p x.2)}

variable {A' : ℝ}

theorem paired_clocks (J : Upper.Context h) (hv : Member W (down p x.2))
    (R₁ : Linearized W (down p x.2)) (w : X) (hρ : ρ' < ρ)
    (P : Launch h x a τ ρ' A e g 0 qs)
    (P' : Launch h x a τ ρ A' e g (offset e g (timeD R₁ w)) qs)
    (h₀ : Tendsto (regV m x e g 0 qs τ) atTop (𝓝 (R₁.path (QCLM w) τ))) :
    let ξ := offset e g (timeD R₁ w)
    Tendsto (fun i => η (e i)*‖EndU ip m x e g ξ qs ρ i‖) atTop (𝓝 0) ∧
      Tendsto (EndV ip m x e g ξ qs ρ) atTop (𝓝 (fieldD R₁ w)) := by
  obtain ⟨_,_,_,_,h₁⟩ := P.travel J
  obtain ⟨_,_,_,_,h₂⟩ := P'.travel J
  have h₃ := unshifted_terminal h₁ R₁ (QCLM w) h₀
  have h₄ := translated_control h₁ J hρ (timeD R₁ w) h₃
  exact terminal_fields h₂ J (annihilate hv R₁ w) h₄

end FoldExit.Shift
