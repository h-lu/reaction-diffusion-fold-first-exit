module

public import Solution.Shift.EarlyClock

@[expose] public section

/-! # Launch up to any common live phase -/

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

def liveTo (ip : IncomingParams p) (m : Family) (x : Input) (ys : ℕ → Input)
    (e ξ : ℕ → ℝ) (ρ : ℝ) :=
  ∀ᶠ i in atTop, last ip m x e ρ i ≤ (reference m x e i).t ∧
    last ip m x e ρ i+ξ i ≤ (perturbed m ys e i).t

lemma slow_edge (P : Fine e g) (ip : IncomingParams p) (z : Contact) (ρ : ℝ) :
    Tendsto (fun i => e i*edge ip z (e i) ρ) atTop (𝓝 z.T) := by
  have hf : Tendsto (fun i => slowTime z (e i) (pole ip 0 z-ρ)) atTop (𝓝 z.T) := by
    simpa [slowTime] using (((eta_at_zero.comp P.eps).pow 2).mul_const (pole ip 0 z-ρ)).const_add z.T
  exact hf.congr' (P.positive.mono fun i he => (mul_div_cancel₀ _ he.ne').symm)

lemma Seed.reaches (P : Seed h x ys τ e g v) (ρ : ℝ) :
    ∀ᶠ i in atTop, τ/e i ≤ last ip m x e ρ i := by
  filter_upwards [P.fine.positive,(slow_edge P.fine ip (contact p 0 m x) ρ).eventually
    (lt_mem_nhds P.before.2)] with i he hi
  exact (div_le_iff₀' he).mpr hi.le

lemma Seed.slab (P : Seed h x ys τ e g v) (hl : liveTo ip m x ys e ξ ρ)
    (hξ : ∀ᶠ i in atTop, τ/8/e i ≤ τ/e i+ξ i) :
    ∀ᶠ i in atTop, Slab h (τ/8) (e i) (reference m x e i) (perturbed m ys e i)
      (ξ i) (τ/e i) (last ip m x e ρ i) := by
  filter_upwards [P.reaches ρ,P.live,hl,hξ] with i ht hi hh hj
  have he := hi.2.1.1
  have hp := P.level.1
  refine ⟨ht,?_,?_⟩
  · intro t hu
    have hl := (div_le_iff₀' he).mp hu.1
    exact ⟨⟨_,P.base,rfl⟩,hi.2.1,⟨(div_pos P.time he).le.trans hu.1,hu.2.trans hh.1⟩,
      by linarith only [hl,P.time]⟩
  intro t hu
  have h₁ := hj.trans (add_le_add_left hu.1 _)
  exact ⟨⟨_,hi.1,rfl⟩,hi.2.1,⟨(div_pos hp he).le.trans h₁,
    (add_le_add_left hu.2 _).trans hh.2⟩,(div_le_iff₀' he).mp h₁⟩

lemma Seed.launch (P : Seed h x ys τ e g v) (hρ : ρ ∈ Ioc (0:ℝ) 1)
    (hl : liveTo ip m x ys e ξ ρ) (hξ : ∀ᶠ i in atTop, τ/8/e i ≤ τ/e i+ξ i)
    (hu : ∃ A > (0:ℝ), startData p m x ys τ e g ξ A) :
    ∃ A, Launch h x (τ/8) τ ρ A e g ξ (perturbed m ys e) := by
  obtain ⟨A,hA,hb⟩ := hu
  exact ⟨A,P.fine,P.base,P.level,P.before,hρ,hA,P.slab hl hξ,hb⟩

end FoldExit.Shift
