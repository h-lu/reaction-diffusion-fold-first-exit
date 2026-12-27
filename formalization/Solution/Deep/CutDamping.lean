module

public import Solution.Deep.CutMultiplication

@[expose] public section

/-! # Decay estimates on each projection of a forced fast equation -/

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

def upperMap (p : Model) (n k : ℕ) : X →L[ℝ] X :=
  scale p n k • ((lower p k).comp (ContinuousLinearMap.id ℝ X - projCLM n))

lemma upper_value (p : Model) (n k : ℕ) (u : X) :
    upperMap p n k u = scale p n k • high n (lower p k u) := by
  simp only [upperMap,ContinuousLinearMap.comp_apply,smul_apply,sub_apply,
    ContinuousLinearMap.id_apply,projCLM_eq_proj,high,map_sub,lower_proj]

lemma upper_norm (p : Model) (n k : ℕ) (u : X) :
    ‖upperMap p n k u‖ = hi p n k u := by
  rw [upper_value,norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos _ _ _),hi,lower_high]

structure Attenuation (p : Model) (A : X →L[ℝ] X) (D : ℝ) : Prop where
  commute : ∀ s ≥ 0, ∀ w, A (heat p s w) = heat p s (A w)
  decay : ∀ s ≥ 0, ∀ w, ‖heat p s (A w)‖ ≤ Real.exp (-D*s) * ‖A w‖

lemma attenuation_low (p : Model) (n : ℕ) : Attenuation p (projCLM n) 0 where
  commute s hs w := by rw [projCLM_eq_proj,projCLM_eq_proj,heat_proj_comm _ _ hs]
  decay s hs w := by simpa only [neg_zero,zero_mul,Real.exp_zero,one_mul] using norm_heat_le p hs (projCLM n w)

lemma attenuation_high (p : Model) (n k : ℕ) : Attenuation p (upperMap p n k) (μ p n) where
  commute s hs w := by
    rw [upper_value,upper_value,lower_heat p k hs,high_heat hs,
      ← heatCLM_eq_heat p s hs,← heatCLM_eq_heat p s hs,map_smul]
  decay s hs w := by
    rw [upper_value,← heatCLM_eq_heat p s hs,map_smul,heatCLM_eq_heat,norm_smul,norm_smul,
      mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (norm_heat_tail_le p hs n _) (norm_nonneg _)

lemma Attenuation.estimate {A : X →L[ℝ] X} (ha : Attenuation p A D)
    (hu : mild p 0 1 0 (Icc 0 T) u₀ f U) (hc : ContinuousOn f (Icc 0 T))
    (hz : Majorant T Z) (hb : ∀ t ∈ Icc 0 T, ‖A (f t - (-γ) • U t)‖ ≤ Z t)
    (ht : t ∈ Icc 0 T) :
    ‖A (U t)‖ ≤ Real.exp (-(γ+D)*t)*‖A u₀‖ + kernel (γ+D) Z t := by
  have hm := map_mild (H:=A) (N:=0) zero_le_one hu (fun _ _ => proj_zero _) ha.commute
  have he (s : ℝ) (hs : 0 ≤ s) (w : X) :
      ‖Real.exp (-γ*s) • heat p s (A w)‖ ≤ Real.exp (-(γ+D)*s)*‖A w‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (ha.decay s hs w) (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,← Real.exp_add,show -γ*s + -D*s = -(γ+D)*s by ring]
  have heq := mild_shift (m:=-γ) (ht.1.trans ht.2) hm (A.continuous.comp_continuousOn hc) t ht
  rw [heq,sub_zero]
  refine (norm_add_le _ _).trans (add_le_add (he _ ht.1 _) ?_)
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ ?_) (kernel_int ht hz _)
  intro s hs
  rw [← map_smul,← map_sub]
  exact (he _ (sub_nonneg.mpr hs.2) _).trans
    (mul_le_mul_of_nonneg_left (hb s ⟨hs.1.le,hs.2.trans ht.2⟩) (Real.exp_pos _).le)

end FoldExit.Deep
