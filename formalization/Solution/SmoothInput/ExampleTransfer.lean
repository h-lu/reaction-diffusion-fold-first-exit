module

public import Solution.SmoothInput.CommonDomain

public section

/-! # Reduction of the fixed-datum assertion to polynomial wave response estimates -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
variable {U : Set X} {F : ℕ → X → ℝ → Exit}
variable {A : Airy} {D : ℕ → Input → Exit} {Y : ℝ} {r₁ r₂ : Run}
variable {H₀ : ℕ} {P : ℝ → Exit}
open FoldExit.Tails
variable {Z : Contact} {n₀ : ℕ}
open FoldExit.Accuracy
variable {B₁ : LagBall ip} {S : StripData ip B₁ B.b} {J₁ : LagRates} {q₀ : ℝ} {Z' : Contact}

theorem example_transfer (ha : admissible p) (hp : p.H = 0)
    (hpair : ∀ {ip : IncomingParams p} {B : Box} {m : Family} {E b θ : ℝ} {I : Leakage.Branch}
      {h : Setup ip B m E b θ I}, Upper.Context h → ∀ W : Domain ip B m, B.δ < W.radius →
      ∀ {s}, Interval h s → ∃ E' ∈ Ioc 0 s, ∃ H₀, laws ha.1 B m b E' H₀) :
    small p (limits p) := by
  apply from_domain ha
  intro ip B m E b θ I h J W hw
  obtain ⟨s,_,hs⟩ := interval_exists J
  obtain ⟨E',he,H₀,hL⟩ := hpair J W hw hs
  have q := hs.restrict he
  exact ⟨B.r,J.fast,B.δ,J.slow,E',q.range,fun _ hr _ hd =>
    limits_on_subboxes ha hp J hw q hL hr hd⟩

end FoldExit.SmoothInput
