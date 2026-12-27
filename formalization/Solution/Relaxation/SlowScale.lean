module

public import Solution.Relaxation.RelaxLimit

public section

/-! # Slow time substitution in a mild trajectory -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Relaxation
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

lemma slow_scale (he : 0 < ε) (hm : mild p 0 1 0 (Icc 0 τ) w f U)
    (ht : t ∈ Icc 0 (τ/ε)) :
    U (ε*t) = heat p (ε*t) w + advance p ε (fun r => f (ε*r)) t := by
  let a : ℝ → X := fun r => heat p (ε*t-r) (f r)
  have heq (r : ℝ) : heat p (ε*(t-r)) (f (ε*r)) = a (ε*r) := by simp only [a,mul_sub]
  rw [(hm.2.2 _ (scaled_mem he ht)).2.2,advance,sub_zero,one_mul]
  simp only [heq,one_mul]
  rw [intervalIntegral.integral_comp_mul_left a he.ne',smul_smul,mul_inv_cancel₀ he.ne',
    one_smul,mul_zero]

end FoldExit.Relaxation
