module

public import Solution.Deep.CutDamping

public section

/-! # Integrated decay of each part, including the transient from time zero -/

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

lemma Attenuation.integrated {A : X →L[ℝ] X} (ha : Attenuation p A D)
    (hu : mild p 0 1 0 (Icc 0 T) u₀ f U) (hc : ContinuousOn f (Icc 0 T))
    (hz : Majorant T Z) (hb : ∀ t ∈ Icc 0 T, ‖A (f t - (-γ) • U t)‖ ≤ Z t)
    (he : 0 ≤ ε) (ht : 0 ≤ T) (hd : 0 < γ+D) :
    (γ+D) * mass ε T (fun t => ‖A (U t)‖) ≤ ε * ‖A u₀‖ + mass ε T Z := by
  have hm : Majorant T (fun t => ‖A (U t)‖) :=
    ⟨(A.continuous.comp_continuousOn hu.2.1).norm,fun _ _ => norm_nonneg _⟩
  have hi : Majorant T (fun t => Real.exp (-(γ+D)*t)*‖A u₀‖) :=
    ⟨by fun_prop,fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)⟩
  have h₁ := mass_mono he ht hm (hi.plus (hz.conv ht (γ+D))) (fun _ => ha.estimate hu hc hz hb)
  rw [mass_add ε ht hi (hz.conv ht _)] at h₁
  rw [← le_div_iff₀' hd,add_div]
  refine h₁.trans (add_le_add ?_ (mass_kernel he ht hz hd))
  rw [mass,intervalIntegral.integral_mul_const]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (int_exp_neg_le hd) (norm_nonneg _)) he).trans_eq (by ring)

lemma low_integral (hu : mild p 0 1 0 (Icc 0 T) u₀ f U) (hc : ContinuousOn f (Icc 0 T))
    (hz : Majorant T Z) (hb : ∀ t ∈ Icc 0 T, lo n (f t - (-γ) • U t) ≤ Z t)
    (he : 0 ≤ ε) (ht : 0 ≤ T) (hg : 0 < γ) :
    γ * mass ε T (fun t => lo n (U t)) ≤ ε * lo n u₀ + mass ε T Z := by
  have h₁ := (attenuation_low p n).integrated (γ:=γ) hu hc hz
    (fun t ht => by rw [projCLM_eq_proj]; exact hb t ht) he ht (by simpa)
  simpa only [add_zero,lo,projCLM_eq_proj] using h₁

lemma high_integral (hu : mild p 0 1 0 (Icc 0 T) u₀ f U) (hc : ContinuousOn f (Icc 0 T))
    (hz : Majorant T Z) (hb : ∀ t ∈ Icc 0 T, hi p n k (f t - (-γ) • U t) ≤ Z t)
    (he : 0 ≤ ε) (ht : 0 ≤ T) (hg : 0 < γ) :
    (γ+μ p n) * mass ε T (fun t => hi p n k (U t)) ≤ ε * hi p n k u₀ + mass ε T Z := by
  have h₁ := (attenuation_high p n k).integrated (γ:=γ) hu hc hz
    (fun t ht => by rw [upper_norm]; exact hb t ht) he ht (add_pos_of_pos_of_nonneg hg (mu_nonneg _ _))
  simpa only [upper_norm] using h₁

end FoldExit.Deep
