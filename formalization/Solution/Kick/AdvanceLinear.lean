module

public import Solution.Kick.DrivenTrial

public section

/-! # Linearity and initial term of the slow Duhamel formula -/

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

lemma advance_sub (p : Model) (he : 0 ≤ ε) (ht : t ∈ Icc 0 T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g₁ (Icc 0 T)) :
    advance p ε (fun s => f s - g₁ s) t = advance p ε f t - advance p ε g₁ t := by
  have heq (s : ℝ) (hs : s ∈ uIcc 0 t) :
      heat p (ε*(t-s)) (f s-g₁ s) = heat p (ε*(t-s)) (f s) - heat p (ε*(t-s)) (g₁ s) := by
    rw [uIcc_of_le ht.1] at hs
    simp only [← heatCLM_eq_heat p _ (mul_nonneg he (sub_nonneg.mpr hs.2)),map_sub]
  rw [advance,advance,advance,intervalIntegral.integral_congr heq,
    intervalIntegral.integral_sub (heat_integrable he hf ht p) (heat_integrable he hg ht p),smul_sub]

lemma advance_smul (p : Model) (he : 0 ≤ ε) (ht : 0 ≤ t) (c : ℝ) (f : ℝ → X) :
    advance p ε (fun s => c • f s) t = c • advance p ε f t := by
  have heq (s : ℝ) (hs : s ∈ uIcc 0 t) :
      heat p (ε*(t-s)) (c • f s) = c • heat p (ε*(t-s)) (f s) := by
    rw [uIcc_of_le ht] at hs
    simp only [← heatCLM_eq_heat p _ (mul_nonneg he (sub_nonneg.mpr hs.2)),map_smul]
  rw [advance,advance,intervalIntegral.integral_congr heq,intervalIntegral.integral_smul,smul_comm]

lemma mild_advance (he : 0 ≤ ε) (ht : t ∈ Icc 0 T)
    (hm : mild p 0 ε 0 (Icc 0 T) w (fun r => ε • f r) U) :
    U t = heat p (ε*t) w + advance p ε f t := by
  have heq (s : ℝ) (hs : s ∈ uIcc 0 t) :
      heat p (ε*(t-s)) (ε • f s) = ε • heat p (ε*(t-s)) (f s) := by
    rw [uIcc_of_le ht.1] at hs
    simp only [← heatCLM_eq_heat p _ (mul_nonneg he (sub_nonneg.mpr hs.2)),map_smul]
  rw [(hm.2.2 t ht).2.2,sub_zero,intervalIntegral.integral_congr heq,
    intervalIntegral.integral_smul,advance]

lemma slow_actual (P : Motion h x y ε T) (ht : t ∈ Icc 0 T) :
    Injection.dv m x y ε t = freeV p x y ε t + advance p ε (dg p m x y ε) t := by
  have heq := mild_advance P.param.1.le ht P.free.2.1
  simp only [restV,Injection.residual,← heatCLM_eq_heat p _ (mul_nonneg P.param.1.le ht.1),
    map_zero,zero_add] at heq
  exact sub_eq_iff_eq_add'.mp heq

lemma slow_source_cont (P : Motion h x y ε T) : ContinuousOn (dg p m x y ε) (Icc 0 T) := by
  have h₁ := (continuous_source (h.H.entry 0 x P.base ε P.param)).2.mono
    (Icc_subset_Icc_right P.live.1)
  have h₂ := (continuous_source (h.H.entry 0 y P.perturbed ε P.param)).2.mono
    (Icc_subset_Icc_right P.live.2)
  unfold dg driftV
  simpa only [proj_zero,Pi.sub_def,Pi.smul_apply,inv_smul_smul₀ P.param.1.ne'] using
    (h₂.const_smul ε⁻¹).sub (h₁.const_smul ε⁻¹)

end FoldExit.Kick
