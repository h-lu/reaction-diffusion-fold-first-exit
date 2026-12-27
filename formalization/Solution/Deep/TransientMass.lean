module

public import Solution.Deep.WeakEntrance

public section

/-! # A slow impulse with integrable transient and vanishing discrepancy -/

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

lemma start_nn (ip : IncomingParams p) (hn : 0 < n) (ha : 0 < α) :
    0 ≤ startError ip m x τ n ε α w := by
  have hm := mu_pos ip.rp.fc.fb.hL hn
  have hp := q_pos p n
  have hc := major_pos ip
  unfold startError; positivity

lemma transient_majorant (ip : IncomingParams p) (hn : 0 < n) (ha : 0 < α) (T : ℝ) :
    Majorant T (transitory ip m x τ n ε α w) :=
  (envelope_majorant _ _ _ _ (major_pos ip).le).plus
    ⟨continuousOn_const,fun _ _ => start_nn ip hn ha⟩

lemma transient_mass (ip : IncomingParams p) (hn : 0 < n) (he : 0 < ε) (hτ : 0 ≤ τ) :
    mass ε (τ/ε) (transitory ip m x τ n ε α w) ≤
      major ip / μ p n + τ * startError ip m x τ n ε α w := by
  have hm := mu_pos ip.rp.fc.fb.hL hn
  unfold transitory
  rw [mass_offset (div_nonneg hτ he.le) _ _ (envelope_majorant _ _ _ _ (major_pos ip).le),
    mul_div_cancel₀ _ he.ne']
  exact add_le_add ((envelope_mass hm he he (major_pos ip).le _).trans_eq (by field_simp)) le_rfl

lemma free_impulse (J : Upper.Context h) (hτ : τ ∈ Ioc 0 J.box.layer.scale.d)
    (P : Perturbation h x y ε T false H n 1 α) (hT : T ≤ τ/ε)
    (ha : 0 < α) (ht : t ∈ Icc 0 T) (w : X) :
    ‖lower p (H+5) (freeV p x y ε t + advance p ε (mainSource p m x y ε) t -
      Separation.mass p H n α • heat p (ε*t) w)‖ ≤
      Separation.mass p H n α * transitory ip m x τ n ε α w t := by
  have hn : 0 < n := by have := P.large.two; omega
  have hl := ip.rp.fc.fb.hL
  rw [add_sub_assoc,map_add]
  refine (norm_add_le _ _).trans ((add_le_add (entrance_small P ha ht.1)
    (kick_error J hτ P hT ha ht (by omega) w)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (entrance_transient ip (mu_pos hl hn) P.param.1 ht.1)
    (mass_pos hl hn ha H).le

end FoldExit.Deep
