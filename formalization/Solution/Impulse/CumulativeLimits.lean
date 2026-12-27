module

public import Solution.Impulse.CumulativeTail

public section

/-! # Concentration of the slow impulse at positive slow times -/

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

lemma cumulative_at (J : Upper.Context h) (hτ : τ ∈ Ioc 0 J.box.layer.scale.d)
    (hx : x ∈ ball p B) (hn : Tendsto N atTop atTop) (hi : ∀ᶠ i in atTop, e i ∈ Ioo 0 E)
    (ha : 0 < α) (hs : s ∈ Ioc 0 τ) (H : ℕ)
    (ht : Tendsto (fun i => impulse p m x τ (N i) (e i)) atTop (𝓝 u)) :
    Tendsto (fun i => (Separation.mass p H (N i) α)⁻¹ • cumulative p m x
      (addPair p false H (N i) 1 α x) (e i) (s / e i)) atTop (𝓝 u) := by
  have hl := ip.rp.fc.fb.hL
  have he := (((Curvature.frequency_limit hl).comp hn).atTop_mul_const hs.1).const_mul_atTop
    (show (0:ℝ)<2 by norm_num)
  have hh : Tendsto (fun i => Real.exp (-2*(μ p (N i)*s))*major ip) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,zero_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp he)).mul_const (major ip)
  have hd : Tendsto (fun i => (Separation.mass p H (N i) α)⁻¹ • cumulative p m x
      (addPair p false H (N i) 1 α x) (e i) (s / e i) - impulse p m x τ (N i) (e i))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [hn.eventually (eventually_gt_atTop 0),hi] with i hn' hi'
    have hp := hi'.1
    have hb := cumulative_gap J hτ hx hn' hi' ha
      ⟨(div_pos hs.1 hp).le,div_le_div_of_nonneg_right hs.2 hp.le⟩ H
    rwa [show e i * μ p (N i) * (s/e i) = μ p (N i)*s by field_simp] at hb
  simpa only [sub_add_cancel,zero_add] using hd.add ht

end FoldExit.Impulse
