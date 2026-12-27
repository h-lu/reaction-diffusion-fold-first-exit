module

public import Solution.Deep.PulseMoment

public section

/-! # Propagation of the leading impulse from the initial time -/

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

lemma transport_gap (J : Upper.Context h) (hτ : τ ∈ Ioc 0 J.box.layer.scale.d)
    (P : Perturbation h x y ε T false H n 1 α) (hT : T ≤ τ/ε) (ht : t ∈ Icc 0 T) :
    ‖lower p 4 (advance p ε (mainSource p m x y ε) t) -
      heat p (ε*t) (lower p 2 (cumulative p m x y ε t))‖ ≤
    (2*major ip / μ p n) * Separation.mass p H n α := by
  have hn : 0 < n := by have := P.large.two; omega
  have hp := major_pos ip
  have hm := one_pos.trans_le P.large.full
  have he := P.param.1
  have hc : 0 ≤ 2*major ip * Separation.mass p H n α := by unfold Separation.mass; positivity
  have h₁ := main_cont P.toMotion
  have h₂ : IntervalIntegrable (fun r => lower p 2 (mainSource p m x y ε r)) volume 0 t :=
    ((lower p 2).continuous.comp_continuousOn (h₁.mono
      (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have h₃ : lower p 2 (cumulative p m x y ε t) =
      ε • ∫ r in (0:ℝ)..t, lower p (2+2) (mainSource p m x y ε r) := by
    rw [cumulative,map_smul,← (lower p 2).intervalIntegral_comp_comm h₂]
    simp only [lower_add]
  rw [h₃]
  refine (advance_delay (k:=2) he.le ht h₁ (envelope_majorant p n ε T hc) ?_).trans ?_
  · intro s hs
    rw [P.input]
    exact moment_point J hτ P.base hn P.param ⟨hs.1,hs.2.trans (ht.2.trans hT)⟩
  exact (envelope_mass hm he he hc T).trans_eq (by field_simp)

end FoldExit.Deep
