module

public import Solution.Deep.FastCut

public section

/-! # The fast equation in any fixed lowered norm on the entire interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Deep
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

lemma Driven.integral (H : Driven p k γ L T u₀ U f P) (hn : Cut p L n) (he : 0 ≤ ε) :
    mass ε T (Convolution.component p k U) ≤ gain p n k γ *
      (ε * ‖lower p k u₀‖ + mass ε T P) := by
  have hx := low_cont H.fast.2.1 n
  have hy := high_cont H.fast.2.1 p n k
  have hz := H.majorant n
  have h₁ := low_integral H.fast H.cont hz (fun t ht => (H.forcing_bound hn ht).1) he H.time H.gamma
  have h₂ := high_integral H.fast H.cont hz (fun t ht => (H.forcing_bound hn ht).2) he H.time H.gamma
  have h₃ := mass_mono he H.time (majorant_norm H.fast.2.1 p k) (hx.plus hy)
    (fun t _ => split_weak p n k (U t))
  rw [mass_add _ H.time hx hy] at h₃
  rw [gain,mul_assoc]
  refine h₃.trans (hn.close H.gamma (mass_nn he H.time hy) ?_ ?_)
  · apply h₁.trans
    unfold forcing
    have hx' := hx.left (half_pos H.gamma).le
    have hy' := hy.left H.lip
    rw [mass_add _ H.time (hx'.plus hy') (H.bound.left (scale_pos _ _ _).le),
      mass_add _ H.time hx' hy',mass_left,mass_left,mass_left]
    linarith only [mul_le_mul_of_nonneg_left (lo_weak p hn.pos k u₀) he]
  apply h₂.trans
  unfold forcing
  have hx' := hx.left (half_pos H.gamma).le
  have hy' := hy.left H.lip
  rw [mass_add _ H.time (hx'.plus hy') (H.bound.left (scale_pos _ _ _).le),
    mass_add _ H.time hx' hy',mass_left,mass_left,mass_left]
  linarith only [mul_le_mul_of_nonneg_left (hi_weak p n k u₀) he]

end FoldExit.Deep
