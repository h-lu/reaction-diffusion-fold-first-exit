module

public import Solution.Injection.ForcedComparison

@[expose] public section

/-! # Removing the heat evolution of unequal initial values -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Injection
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

def residual (p : Model) (D : ℝ) (w : X) (U : ℝ → X) (t : ℝ) :=
  U t - heat p (D*t) w

lemma remove_initial (hd : 0 ≤ D) (h₁ : mild p 0 D 0 (Icc 0 T) u₀ f U)
    (h₂ : mild p 0 D 0 (Icc 0 T) v₀ g₁ V) :
    mild p 0 D 0 (Icc 0 T) 0 (fun t => f t - g₁ t)
      (residual p D (u₀-v₀) (fun t => U t - V t)) := by
  have hc := continuousOn_heat_apply_pair p (s:=fun t => D*t) (u:=fun _ => u₀-v₀)
    (A:=Icc 0 T) (by fun_prop) (fun _ ht => mul_nonneg hd ht.1) continuousOn_const
  refine ⟨by simp [residual,h₁.1,h₂.1,heat_zero],(h₁.2.1.sub h₂.2.1).sub hc,?_⟩
  intro t ht
  obtain ⟨_,hi₁,he₁⟩ := h₁.2.2 t ht
  obtain ⟨_,hi₂,he₂⟩ := h₂.2.2 t ht
  have heq (s : ℝ) (hs : s ∈ uIoc 0 t) :
      heat p (D*(t-s)) (f s-g₁ s) = heat p (D*(t-s)) (f s) - heat p (D*(t-s)) (g₁ s) := by
    rw [uIoc_of_le ht.1] at hs
    simp only [← heatCLM_eq_heat p _ (mul_nonneg hd (sub_nonneg.mpr hs.2)),map_sub]
  refine ⟨proj_zero _,(hi₁.sub hi₂).congr (fun s hs => (heq s hs).symm),?_⟩
  dsimp only [residual]
  rw [intervalIntegral.integral_congr_ae (Eventually.of_forall heq),
    intervalIntegral.integral_sub hi₁ hi₂,he₁,he₂,sub_zero]
  simp only [← heatCLM_eq_heat p _ (mul_nonneg hd ht.1),map_zero,map_sub]
  abel

lemma Forced.fast_uniform (H : Forced p j ε T γ L U V f g₁ P R)
    (hA : 0 ≤ A) (hB : ∀ t ∈ Icc 0 T, L*component p j V t + P t ≤ A) (hs : s ∈ Icc 0 T) :
    component p j U s ≤ 2/γ*A := by
  have hh := lower_mild zero_le_one H.fast j
  rw [map_zero] at hh
  have he := Recovery.damped (t:=s) H.gamma hA hh ((lower p j).continuous.comp_continuousOn H.cont)
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖lower p j (f t) - (-γ) • lower p j (U t)‖ ≤ γ/2 * ‖lower p j (U t)‖ + A := by
    rw [← map_smul,← map_sub]
    exact (H.fastBound t ht).trans (by rw [add_assoc]; exact add_le_add le_rfl (hB t ht))
  simpa only [Convolution.component,norm_zero,mul_zero,zero_add] using he hb hs

end FoldExit.Injection
