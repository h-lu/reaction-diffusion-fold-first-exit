module

public import Solution.Impulse.ScaledPulse

@[expose] public section

/-! # Exponential tail in the slow impulse before the fixed cutoff -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Impulse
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

def major (ip : IncomingParams p) := 4*cost p 0*ip.R_inc

lemma major_pos (ip : IncomingParams p) : 0 < major ip :=
  mul_pos (mul_pos (by norm_num) (cost_pos _ _)) ip.hR_inc_pos

lemma shape_control (J : Upper.Context h) (hτ : τ ∈ Ioc 0 J.box.layer.scale.d)
    (hx : x ∈ ball p B) (hn : 0 < n) (he : ε ∈ Ioo 0 E) :
    IntegrableOn (shape p m x τ n ε) (Ici 0) ∧
    ∀ s ≥ 0, ‖shape p m x τ n ε s‖ ≤ Real.exp (-2*s)*major ip := by
  obtain ⟨hc,hb⟩ := background_control J hτ hx hn he
  have hl := ip.rp.fc.fb.hL
  have hi (s : ℝ) (hs : 0 ≤ s) := weighted_bound hl hn one_pos hs (hb s hs)
  exact ⟨(Sampling.exp_envelope (major ip)).mono'
    ((weighted_continuous hl n 1 hc).aestronglyMeasurable measurableSet_Ici)
    ((ae_restrict_mem measurableSet_Ici).mono fun _ hs => hi _ hs),hi⟩

lemma primitive_gap (hF : IntegrableOn f (Ici 0)) (ht : 0 ≤ t)
    (hf : ∀ s ≥ 0, ‖f s‖ ≤ Real.exp (-2*s)*C) :
    ‖(2:ℕ) • (∫ s in (0:ℝ)..t, f s) - (2:ℕ) • (∫ s in Ici (0:ℝ), f s)‖ ≤
      Real.exp (-2*t)*C := by
  rw [← smul_sub,← intervalIntegral.integral_Ici_sub_Ici' hF
    (hF.mono_set (Ici_subset_Ici.mpr ht)),sub_right_comm,sub_self,zero_sub,
    two_smul ℕ,← two_smul ℝ,norm_smul,norm_neg,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (memory_decay (by norm_num) ht hf)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma cumulative_gap (J : Upper.Context h) (hτ : τ ∈ Ioc 0 J.box.layer.scale.d)
    (hx : x ∈ ball p B) (hn : 0 < n) (he : ε ∈ Ioo 0 E) (ha : 0 < α)
    (ht : t ∈ Icc 0 (τ/ε)) (H : ℕ) :
    ‖(Separation.mass p H n α)⁻¹ • cumulative p m x (addPair p false H n 1 α x) ε t -
        impulse p m x τ n ε‖ ≤ Real.exp (-2*(ε*μ p n*t))*major ip := by
  have hl := ip.rp.fc.fb.hL
  have hm := mass_pos hl hn ha H
  rw [cumulative_eq hl h.hh he.1 hn ht,inv_smul_smul₀ hm.ne']
  obtain ⟨hi,hb⟩ := shape_control J hτ hx hn he
  exact primitive_gap hi (mul_nonneg (mul_pos he.1 (mu_pos hl hn)).le ht.1) hb

lemma impulse_le (J : Upper.Context h) (hτ : τ ∈ Ioc 0 J.box.layer.scale.d)
    (hx : x ∈ ball p B) (hn : 0 < n) (he : ε ∈ Ioo 0 E) :
    ‖impulse p m x τ n ε‖ ≤ major ip := by
  obtain ⟨hi,hb⟩ := shape_control J hτ hx hn he
  simpa only [impulse,shape,intervalIntegral.integral_same,smul_zero,zero_sub,norm_neg,mul_zero,
    Real.exp_zero,one_mul] using primitive_gap hi le_rfl hb

end FoldExit.Impulse
