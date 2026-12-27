module

public import Solution.Probe.SlowProbe

@[expose] public section

/-! # Choosing a common relative open set of backgrounds -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Probe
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
  {J : Upper.Context h} {r : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
open FoldExit.Span FoldExit.Shift FoldExit.Match FoldExit.Sensitivity FoldExit.Relaxation
variable {W : Sensitivity.Domain ip B m} {H : ℕ} {N φ ψ : ℕ → ℕ} {ys : ℕ → Input} {e g ξ μ₀ : ℕ → ℝ}
variable {lam : Option ℝ} {hl : 0 < p.L} {F₀ : ℕ → Input → Exit} {τ E' : ℝ} {A₀ : Airy} {a₀ b₀ : Exit}
open FoldExit.Separation FoldExit.Injection FoldExit.Leakage
variable {fast : Bool} {d l : ℕ} {α : ℝ} {D₁ : Box} {R₁ : Linearized W (down p x.2)}
variable {f : Option ℝ → X}
open FoldExit.Detection FoldExit.Accuracy
variable {F₁ : Option ℝ → Direction} {ρ : ℝ}

structure Effective (h : Setup ip B m E b θ I) (W : Sensitivity.Domain ip B m)
    (d : ℕ) (fast : Bool) (F₁ : Option ℝ → Direction) : Prop where
  trace : ∀ {x j α} (P : Base h x j α fast) (R₁ : Linearized W (down p x.2)),
    Responds P R₁ d (fun l => F₁ l j x)
  witness : ∀ a ∈ Ioc 0 (min B.r b), ∀ δ ∈ Ioc 0 (min B.δ b), ∀ l, allowed l →
    let D := (⟨B.b,B.ρ,a,δ⟩ : Box)
    ∃ j > 0, ∃ x, interiorData p D x ∧ ContinuousWithinAt (F₁ l j) (ball p D) x ∧
      visible B m (F₁ l) p j x

theorem Effective.open_pair (A : Effective h W d fast F₁) (J : Upper.Context h)
    (hw : B.δ < W.radius) (hi : I.idx = some d)
    (hr : a ∈ Ioc 0 (min B.r b)) (hd : δ ∈ Ioc 0 (min B.δ b))
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hg : regime p fast d N e) (hc : Covers p d fast N e)
    (ha : allowed lam) (hlam : approaches (fun i => e i*μ p (N i)) lam) :
    let D := (⟨B.b,B.ρ,a,δ⟩ : Box)
    ∃ j > 0, ∃ x, interiorData p D x ∧
      ∀ᶠ y in 𝓝 x, interiorData p D y → finiteInput y → responds p m fast d j N e y := by
  intro D
  obtain ⟨j,hj,x,hx,hc',hv⟩ := A.witness a hr δ hd lam ha
  have hs : ball p D ⊆ ball p B := fun _ hy => (Upper.subdata hr.2 hd.2 hy).1
  refine ⟨j,hj,x,hx,?_⟩
  filter_upwards [hv.near h hw hx.mem hs hc'] with y hy h₁ h₂
  obtain ⟨R⟩ := (ball_member h.hh hw (hs h₁.mem)).linearized
  filter_upwards [base_eventually h hr.2 hd.2 hj h₁ h₂ fast] with α P
  exact ⟨_,hy h₁,time_limit (P:=P) (A.trace P R) hi J hw hn he hg hc ha hlam⟩

end FoldExit.Probe
