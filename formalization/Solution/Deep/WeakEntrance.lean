module

public import Solution.Deep.ImpulseError

@[expose] public section

/-! # The linear initial wave in a sufficiently low norm -/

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

lemma entrance_ratio (hl : 0 < p.L) (hn : 0 < n) (ha : 0 < α) :
    waveSize p H n (H+4) α ≤ Separation.mass p H n α * (2/(α*q p n)) := by
  have hm := mu_pos hl hn
  have hp := q_pos p n
  rw [waveSize,height,pow_add,Real.sqrt_mul (by positivity),
    show (4:ℕ) = 2*2 by decide,pow_mul,Real.sqrt_sq (by positivity),mass_formula]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

lemma entrance_small (P : Perturbation h x y ε T false H n j α)
    (ha : 0 < α) (ht : 0 ≤ t) :
    ‖lower p (H+5) (freeV p x y ε t)‖ ≤ Separation.mass p H n α * (2/(α*q p n)) := by
  have hn : 0 < n := by have := P.large.two; omega
  have he := mul_nonneg P.param.1.le ht
  rw [freeV,P.input,(pair_initial h.hh).2,ite_eq_right Bool.false_ne_true,lower_heat p _ he]
  exact (norm_heat_le p he _).trans ((wave_negative h.hh P.amp (H+4)).trans
    (entrance_ratio ip.rp.fc.fb.hL hn ha))

def startError (ip : IncomingParams p) (m : Family) (x : Input) (τ : ℝ) (n : ℕ) (ε α : ℝ) (w : X) :=
  2/(α*q p n) + 2*major ip / μ p n + ‖impulse p m x τ n ε - lower p 2 w‖

def transitory (ip : IncomingParams p) (m : Family) (x : Input) (τ : ℝ)
    (n : ℕ) (ε α : ℝ) (w : X) (t : ℝ) :=
  Injection.envelope p n ε (major ip) t + startError ip m x τ n ε α w

lemma entrance_transient (ip : IncomingParams p) (hm : 0 < μ p n)
    (he : 0 < ε) (ht : 0 ≤ t) :
    2/(α*q p n) + lag ip m x τ n ε w t ≤ transitory ip m x τ n ε α w t := by
  have h₁ := mul_nonneg (mul_pos he hm).le ht
  have h₂ : Real.exp (-2*(ε*μ p n*t)) ≤ Real.exp (-(μ p n*ε)*t) := by
    rw [neg_mul (μ p n*ε),mul_comm (μ p n)]
    exact Real.exp_le_exp.mpr (by linarith only [h₁])
  unfold lag transitory Injection.envelope startError
  linarith only [mul_le_mul_of_nonneg_left h₂ (major_pos ip).le]

end FoldExit.Deep
