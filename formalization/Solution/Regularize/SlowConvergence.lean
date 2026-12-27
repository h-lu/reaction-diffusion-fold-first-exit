module

public import Solution.Regularize.SpatialOrders

@[expose] public section

/-! # Strong recovery of the normalized slow difference -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularize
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
variable {o o' : Order}

def deltaV (p : Model) (m : Family) (x y : Input) (H n : ℕ) (α ε t : ℝ) :=
  (Separation.mass p H n α)⁻¹ • Injection.dv m x y ε t

def deltaU (p : Model) (m : Family) (x y : Input) (H n : ℕ) (α ε t : ℝ) :=
  (Separation.mass p H n α)⁻¹ • Injection.du m x y ε t

theorem slow_convergence (S : Slice J x H τ) (P : Batch h x H α τ ys N e w)
    (D : Accurate m x tr) (hb : ∀ᶠ i in atTop, ∀ t ∈ Icc 0 (τ/e i), ‖(tr i).η t‖ ≤ C)
    (hs : s ∈ Ioc 0 τ) (hz : Tendsto (fun i => (tr i).η (s/e i)) atTop (𝓝 z)) :
    Tendsto (fun i => deltaV p m x (ys i) H (N i) α (e i) (s/e i)) atTop (𝓝 z) := by
  obtain ⟨A,hA,hM⟩ := slice_smoothing S P D hb hs.1 (H+5)
  refine recover_strong (k:=H+5) (p:=p) hA ?_ ?_
  · filter_upwards [P.positive,hM] with i he hi
    exact (hi _ ⟨div_nonneg hs.1.le he.le,div_le_div_of_nonneg_right hs.2 he.le⟩
      (mul_div_cancel₀ _ he.ne').symm.le).slow
  have hl := (S.point P D hs).add (((lower p (H+5)).continuous.tendsto z).comp hz)
  simpa only [Function.comp_def,Trial.errV,map_sub,sub_add_cancel,zero_add,deltaV] using hl

end FoldExit.Regularize
