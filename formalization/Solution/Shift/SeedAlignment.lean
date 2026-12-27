module

public import Solution.Shift.Survival

public section

/-! # Cancellation from a single live interval -/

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
variable {ys : ℕ → Input}

lemma Seed.moved (P : Seed h x ys τ e g v) (hρ : ρ' < ρ)
    (hl : liveTo ip m x ys e 0 ρ') (c : ℝ) :
    liveTo ip m x ys e (offset e g c) ρ := by
  filter_upwards [hl,edge_room (ip:=ip) (z₀:=contact p 0 m x) P.fine 0 hρ,
    edge_room (ip:=ip) (z₀:=contact p 0 m x) P.fine c hρ] with i hi h₁ h₂
  simp only [Pi.zero_apply,offset,zero_mul,zero_div,add_zero] at hi h₁
  exact ⟨h₁.trans hi.1,h₂.trans hi.2⟩

lemma Seed.translated (P : Seed h x ys τ e g v) (J : Upper.Context h) (hρ : ρ ∈ Ioc (0:ℝ) 1)
    (hρ' : ρ' < ρ) (hl : liveTo ip m x ys e 0 ρ') (c : ℝ) :
    ∃ A, Launch h x (τ/8) τ ρ A e g (offset e g c) (perturbed m ys e) :=
  P.launch hρ (P.moved hρ' hl c) (slow_room P.fine c (by linarith only [P.time]))
    (P.start J c)

theorem Seed.aligned (J : Upper.Context h) (hv : Member W (down p x.2))
    (R₁ : Linearized W (down p x.2)) (w : X)
    (P : Seed h x ys τ e g (R₁.path (QCLM w) τ)) (hρ : ρ ∈ Ioc (0:ℝ) 1)
    (hl : liveTo ip m x ys e 0 (ρ/2)) :
    let ξ := offset e g (timeD R₁ w)
    let qs := perturbed m ys e
    Tendsto (fun i => η (e i)*‖EndU ip m x e g ξ qs ρ i‖) atTop (𝓝 0) ∧
      Tendsto (EndV ip m x e g ξ qs ρ) atTop (𝓝 (fieldD R₁ w)) := by
  have hs := half_lt_self hρ.1
  obtain ⟨_,h₁⟩ := P.launch ⟨half_pos hρ.1,hs.le.trans hρ.2⟩ hl (by
    filter_upwards [P.fine.positive] with i hi
    rw [Pi.zero_apply,add_zero]
    exact div_le_div_of_nonneg_right (by linarith only [P.time]) hi.le) P.fields
  obtain ⟨_,h₂⟩ := P.translated J hρ hs hl (timeD R₁ w)
  exact paired_clocks J hv R₁ w hs h₁ h₂ P.response

end FoldExit.Shift
