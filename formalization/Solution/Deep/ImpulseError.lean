module

public import Solution.Deep.PulseTransport

@[expose] public section

/-! # Comparison with an instantaneous kick in the slow variable -/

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

def lag (ip : IncomingParams p) (m : Family) (x : Input) (τ : ℝ) (n : ℕ) (ε : ℝ)
    (w : X) (t : ℝ) :=
  2*major ip / μ p n + (Real.exp (-2*(ε*μ p n*t))*major ip +
    ‖impulse p m x τ n ε - lower p 2 w‖)

lemma kick_error (J : Upper.Context h) (hτ : τ ∈ Ioc 0 J.box.layer.scale.d)
    (P : Perturbation h x y ε T false H n 1 α) (hT : T ≤ τ/ε) (ha : 0 < α)
    (ht : t ∈ Icc 0 T) (hk : 4 ≤ k) (w : X) :
    ‖lower p k (advance p ε (mainSource p m x y ε) t -
      Separation.mass p H n α • heat p (ε*t) w)‖ ≤
    Separation.mass p H n α * lag ip m x τ n ε w t := by
  have hn : 0 < n := by have := P.large.two; omega
  have hm := mass_pos ip.rp.fc.fb.hL hn ha H
  have he := mul_nonneg P.param.1.le ht.1
  have h₁ := cumulative_gap J hτ P.base hn P.param ha ⟨ht.1,ht.2.trans hT⟩ H
  rw [← P.input] at h₁
  have h₂ := (norm_sub_le_norm_sub_add_norm_sub _ (impulse p m x τ n ε)
    (lower p 2 w)).trans (add_le_add h₁ le_rfl)
  have h₃ := mul_le_mul_of_nonneg_left h₂ hm.le
  rw [← Real.norm_of_nonneg hm.le,← norm_smul,smul_sub,Real.norm_of_nonneg hm.le,
    smul_inv_smul₀ hm.ne'] at h₃
  refine (Correction.lower_antitone p hk _).trans ?_
  rw [map_sub,map_smul,lower_heat p _ he,show 4=2+2 from rfl,lower_add p 2 2 w,lag,
    mul_add,mul_comm (Separation.mass _ _ _ _) (2*_/_)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (heat p (ε*t) (lower p 2
    (cumulative p m x y ε t))) _).trans (add_le_add (transport_gap J hτ P hT ht) ?_)
  have heq : Separation.mass p H n α • heat p (ε*t) (lower p 2 (lower p 2 w)) =
      heat p (ε*t) (lower p 2 (Separation.mass p H n α • lower p 2 w)) := by
    simp only [← heatCLM_eq_heat p _ he,map_smul]
  rw [heq]
  refine (heat_difference p he _ _).trans ?_
  rw [← map_sub]
  exact (Correction.lower_antitone p (show 0 ≤ 2 by omega) _).trans (by rw [lower_zero]; exact h₃)

end FoldExit.Deep
