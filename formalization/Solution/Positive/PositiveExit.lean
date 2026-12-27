module

public import Solution.Positive.EndCorrection

@[expose] public section

/-! # The full normalized exit for a general positive parameter batch -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Positive
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}
variable {seqU : ℕ → ℝ → X}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m}
variable {lam : Option ℝ} {hl : 0 < p.L}
open FoldExit.Relaxation
variable {d₁ d₂ T₀ T₁ d₀ : ℝ} {a₀ b₀ : Input} {r₀ : Run}
  {Y₁ Y₂ F₀ G₀ : ℝ → Input} {A₀ A₁ : ℝ → Input →L[ℝ] Input}
variable {E' : ℝ} {rs rs' : ℕ → Run} {xs : ℕ → Input}

def Variation.response (D : Variation hl a r₁ w) :=
  correction a (D.path r₁.t) (endVelocity p a r₁)

theorem exit_limit {σ : ℕ → ℝ} (P : Approach J x a A ys e)
    (hd : Tendsto (fun i => scaledGap m x (ys i) (e i) (σ i)
      (commonEnd m x (ys i) (e i))) atTop (𝓝 y)) :
    Tendsto (fun i => (σ i)⁻¹ • (actual 0 m (e i) (ys i) - actual 0 m (e i) x))
      atTop (𝓝 (correction a y (endVelocity p a (m.run 0 a x)))) := by
  have hv : 0 < normal (endVelocity p a (m.run 0 a x)) := P.limit.cross P.base
  have hl := (normal.continuous.tendsto _).comp P.last
  refine (correction_limit P.parameters hd P.last hv.ne').congr' ?_
  filter_upwards [P.data,hl.eventually (lt_mem_nhds hv)] with i hi hi'
  exact (correction_eq ((hi.1.hits hi.2).trans (hi.1.hits P.base).symm) hi'.ne' _).symm

theorem positive_response (S : Slice J x H τ) (P : Batch h x H α τ ys N e w)
    (Q : Approach J x a A ys e) (D : Variation hl a (m.run 0 a x) w) :
    Tendsto (fun i => (Separation.mass p H (N i) α)⁻¹ •
      (actual 0 m (e i) (ys i)-actual 0 m (e i) x)) atTop (𝓝 D.response) :=
  exit_limit Q (positive_endpoint S P Q D)

end FoldExit.Positive
