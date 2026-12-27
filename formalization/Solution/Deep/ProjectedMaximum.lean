module

public import Solution.Deep.DeepMass

public section

/-! # A time independent estimate for each damped projection -/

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

lemma kernel_bounded (hd : 0 < D) (hz : Majorant T Z) (ht : t ∈ Icc 0 T)
    (hb : ∀ s ∈ Icc 0 T, Z s ≤ C) : kernel D Z t ≤ C / D := by
  have hi := intervalIntegral.integral_comp_sub_left (fun x => Real.exp (-D*x)) t (a:=0) (b:=t)
  rw [sub_self,sub_zero] at hi
  have hc := (hz.nn _ ht).trans (hb _ ht)
  have hC : Majorant T (fun _ => C) := ⟨continuousOn_const,fun _ _ => hc⟩
  refine (intervalIntegral.integral_mono_on ht.1 (kernel_int ht hz D) (kernel_int ht hC D)
    (fun s hs => mul_le_mul_of_nonneg_left (hb s ⟨hs.1,hs.2.trans ht.2⟩) (Real.exp_pos _).le)).trans ?_
  rw [intervalIntegral.integral_mul_const,hi]
  exact (mul_le_mul_of_nonneg_right (int_exp_neg_le hd) hc).trans_eq (by ring)

lemma Attenuation.maximum {A : X →L[ℝ] X} (ha : Attenuation p A D)
    (hu : mild p 0 1 0 (Icc 0 T) u₀ f U) (hc : ContinuousOn f (Icc 0 T))
    (hz : Majorant T Z) (hb : ∀ t ∈ Icc 0 T, ‖A (f t - (-γ) • U t)‖ ≤ Z t)
    (hd : 0 < γ+D) (hc' : ∀ t ∈ Icc 0 T, Z t ≤ C) (ht : t ∈ Icc 0 T) :
    (γ+D)*‖A (U t)‖ ≤ (γ+D)*‖A u₀‖ + C := by
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) ht.1)
  have h₁ := (ha.estimate hu hc hz hb ht).trans (add_le_add
    (mul_le_of_le_one_left (norm_nonneg _) he) (kernel_bounded hd hz ht hc'))
  apply (mul_le_mul_of_nonneg_left h₁ hd.le).trans
  rw [mul_add,mul_div_cancel₀ _ hd.ne']

lemma Driven.max_pair (H : Driven p k γ L T u₀ U f P) (hn : Cut p L n)
    (hc : ∀ t ∈ Icc 0 T, forcing p n k γ L U P t ≤ C) (ht : t ∈ Icc 0 T) :
    γ * lo n (U t) ≤ γ * lo n u₀ + C ∧
    (γ+μ p n) * hi p n k (U t) ≤ (γ+μ p n) * hi p n k u₀ + C := by
  constructor
  · have h₁ := (attenuation_low p n).maximum (γ:=γ) H.fast H.cont (H.majorant n)
      (fun s hs => by rw [projCLM_eq_proj]; exact (H.forcing_bound hn hs).1)
      (by simpa using H.gamma) hc ht
    simpa only [add_zero,lo,projCLM_eq_proj] using h₁
  have h₂ := (attenuation_high p n k).maximum (γ:=γ) H.fast H.cont (H.majorant n)
    (fun s hs => by rw [upper_norm]; exact (H.forcing_bound hn hs).2)
    (add_pos_of_pos_of_nonneg H.gamma (mu_nonneg _ _)) hc ht
  simpa only [upper_norm] using h₂

end FoldExit.Deep
