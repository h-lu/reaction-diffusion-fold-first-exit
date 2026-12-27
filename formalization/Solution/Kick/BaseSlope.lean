module

public import Solution.Deep.TransientLimit

public section

/-! # Dissipation at the unperturbed actual trajectory -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kick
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

lemma repeated (φ : Reaction) (p : Model) (u v : X) (ε : ℝ) :
    chord p φ ε u v ε u v = react p φ ε u v := by
  have hh (s : ℝ) (w : X) : Tails.mix w w s = w := by
    rw [Tails.mix,← add_smul,sub_add_cancel,one_smul]
  simp only [chord,between,mix_self,hh,intervalIntegral.integral_const,sub_zero,one_smul]

lemma cost_mono (p : Model) (hk : i ≤ k) : cost p i ≤ cost p k := by
  unfold cost prodCost
  gcongr
  norm_num

lemma small_slope (hp : quadraticModel p) (H : Motion h x y ε T) (ht : t ∈ Icc 0 T) :
    controls p 0 ((2:ℝ) • (m.run 0 ε x).u t - flat (-dissipation p B.b)) (dissipation p B.b/2) := by
  let H' : Motion h x x ε T :=
    ⟨H.base,H.base,H.localBase,H.localBase,H.param,H.small,H.unit,H.time,H.width⟩
  have hl := ip.rp.fc.fb.hL
  have he : LocalFlow.coeff p (dx p.f) ε (m.run 0 ε x) (m.run 0 ε x) t =
      (2:ℝ) • (m.run 0 ε x).u t := by
    rw [LocalFlow.coeff,repeated]
    apply values_ext hl
    intro s hs
    rw [react_value hl (h.W.region.fast.partial (1,0,0)) (H'.pair ht).data.start hs,
      value_smul]
    exact congrFun (Sampling.quadratic_slopes hp.1).1 _
  have ha := (H'.matrix ht).fu
  rw [he] at ha
  obtain ⟨A,hA,hb⟩ := ha
  exact ⟨A,hA.drop (Nat.zero_le _),
    (mul_le_mul_of_nonneg_right (cost_mono p (Nat.zero_le _)) hA.nn).trans hb⟩

lemma shift_identity (hl : 0 < p.L) (γ : ℝ) (u ξ η : X) :
    fastLinear p u ξ η - (-γ) • ξ - mulX p ((2:ℝ) • u - flat (-γ)) ξ = -η := by
  unfold fastLinear
  rw [← mulXCLM_apply p hl (_-_) ξ,map_sub,sub_apply,mulXCLM_apply,mulXCLM_apply,mulX_flat p hl]
  abel

end FoldExit.Kick
