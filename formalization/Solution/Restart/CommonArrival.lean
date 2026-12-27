module

public import Solution.Restart.RemainingTime

public section

/-! # Both solutions reach every fixed phase before the pole -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Restart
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
open FoldExit.Shift

lemma reaches_phase (P : Fine e g) (hρ : 0 < ρ)
    (ht : Tendsto (remain ip m x e ξ qs ρ) atTop (𝓝 ρ)) :
    ∀ᶠ i in atTop, last ip m x e ρ i+ξ i < (qs i).t := by
  filter_upwards [P.positive,ht.eventually (lt_mem_nhds hρ)] with i hi hh
  exact sub_pos.mp (pos_of_mul_pos_right hh (eta_positive hi).le)

lemma live_phase (J : Upper.Context h) (P : Seed h x ys τ e g v) (hw : B.δ < W.radius)
    (hρ : 0 < ρ) : liveTo ip m x ys e 0 ρ := by
  filter_upwards [reaches_phase P.fine hρ (remain_left J P ρ),
    reaches_phase P.fine hρ (remain_right J P hw 0 ρ)] with i hi hj
  simp only [Shift.offset,Pi.zero_apply,zero_mul,zero_div,add_zero] at hi hj ⊢
  exact ⟨hi.le,hj.le⟩

theorem common_arrival (J : Upper.Context h) (hw : B.δ < W.radius)
    (R₁ : Linearized W (down p x.2)) (w : X)
    (P : Seed h x ys τ e g (R₁.path (QCLM w) τ)) (hρ : ρ ∈ Ioc (0:ℝ) 1) :
    let ξ := Shift.offset e g (timeD R₁ w)
    let qs := Shift.perturbed m ys e
    Tendsto (fun i => η (e i)*‖EndU ip m x e g ξ qs ρ i‖) atTop (𝓝 0) ∧
      Tendsto (EndV ip m x e g ξ qs ρ) atTop (𝓝 (fieldD R₁ w)) :=
  P.aligned J (ball_member h.hh hw P.base) R₁ w hρ (live_phase J P hw (half_pos hρ.1))

end FoldExit.Restart
