module

public import Solution.Deep.AdvanceEstimate

public section

/-! # The first time moment of the rescaled quadratic source -/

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

lemma first_moment (s : ℝ) :
    s*Real.exp (-2*s) ≤ Real.exp (-s) := by
  rw [show -2*s = -s + -s by ring,Real.exp_add,← mul_assoc]
  apply mul_le_of_le_one_left (Real.exp_pos _).le
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp s]

lemma main_cont (H : Motion h x y ε T) : ContinuousOn (mainSource p m x y ε) (Icc 0 T) := by
  have hu := ((h.H.entry 0 x H.base ε H.param).stopped.mild H.live.1).1.2.1
  have hv := (directions H).2.2
  unfold mainSource Impulse.leading
  simp only [← QCLM_eq_Q,← mulXCLM_apply p ip.rp.fc.fb.hL]
  fun_prop

lemma main_point (J : Upper.Context h) (hτ : τ ∈ Ioc 0 J.box.layer.scale.d)
    (hx : x ∈ ball p B) (hn : 0 < n) (he : ε ∈ Ioo 0 E) (ht : t ∈ Icc 0 (τ/ε)) :
    ‖lower p 2 (mainSource p m x (addPair p false H n 1 α x) ε t)‖ ≤
      (2*height p H n α^2) * (Real.exp (-2*(ε*μ p n*t))*major ip) := by
  have hl := ip.rp.fc.fb.hL
  rw [main_at hl h.hh he.1 hn ht,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((shape_control J hτ hx hn he).2 _
    (mul_nonneg (mul_pos he.1 (mu_pos hl hn)).le ht.1)) (by positivity)

lemma moment_point (J : Upper.Context h) (hτ : τ ∈ Ioc 0 J.box.layer.scale.d)
    (hx : x ∈ ball p B) (hn : 0 < n) (he : ε ∈ Ioo 0 E) (ht : t ∈ Icc 0 (τ/ε)) :
    ε*t * ‖lower p 2 (mainSource p m x (addPair p false H n 1 α x) ε t)‖ ≤
      envelope p n ε (2*major ip * Separation.mass p H n α) t := by
  have hm := mu_pos ip.rp.fc.fb.hL hn
  have hp := major_pos ip
  refine (mul_le_mul_of_nonneg_left (main_point J hτ hx hn he ht)
    (mul_nonneg he.1.le ht.1)).trans ?_
  have hs := first_moment (ε*μ p n*t)
  have hc : 0 ≤ 2*major ip * Separation.mass p H n α := by unfold Separation.mass; positivity
  rw [Injection.envelope,neg_mul (μ p n*ε),mul_comm (μ p n)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hc)
  unfold Separation.mass
  apply le_of_eq
  field_simp

end FoldExit.Deep
