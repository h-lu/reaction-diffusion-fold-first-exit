module

public import Solution.Deep.TransientMass

public section

/-! # Vanishing transient at each positive slow time and in slow time integral -/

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

lemma start_limit (ip : IncomingParams p) (hn : Tendsto N atTop atTop) (ha : 0 < α)
    (hi : Tendsto (fun i => impulse p m x τ (N i) (e i)) atTop (𝓝 (lower p 2 w))) :
    Tendsto (fun i => startError ip m x τ (N i) (e i) α w) atTop (𝓝 0) := by
  have hm := (Curvature.frequency_limit ip.rp.fc.fb.hL).comp hn
  have hq : Tendsto (fun i => q p (N i)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hm
  have h₁ := (tendsto_const_nhds (x := (2:ℝ))).div_atTop (hq.const_mul_atTop ha)
  have h₂ := (tendsto_const_nhds (x := 2*major ip)).div_atTop hm
  simpa only [startError,Function.comp_def,zero_add] using
    (h₁.add h₂).add (tendsto_iff_norm_sub_tendsto_zero.mp hi)

lemma transient_integral_limit (ip : IncomingParams p) (hn : Tendsto N atTop atTop)
    (he : ∀ᶠ i in atTop, 0 < e i) (ht : 0 ≤ τ) (ha : 0 < α)
    (hi : Tendsto (fun i => impulse p m x τ (N i) (e i)) atTop (𝓝 (lower p 2 w))) :
    Tendsto (fun i => mass (e i) (τ/e i) (transitory ip m x τ (N i) (e i) α w)) atTop (𝓝 0) := by
  have hm := (Curvature.frequency_limit ip.rp.fc.fb.hL).comp hn
  have hh := ((tendsto_const_nhds (x := major ip)).div_atTop hm).add
    ((start_limit ip hn ha hi).const_mul τ)
  rw [mul_zero,zero_add] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [he,hn.eventually (eventually_gt_atTop 0)] with i hi' hn'
    exact mass_nn hi'.le (div_nonneg ht hi'.le) (transient_majorant ip hn' ha _)
  filter_upwards [he,hn.eventually (eventually_gt_atTop 0)] with i hi' hn'
  exact transient_mass ip hn' hi' ht

lemma transient_limit (ip : IncomingParams p) (hn : Tendsto N atTop atTop)
    (he : ∀ᶠ i in atTop, 0 < e i) (hs : 0 < s) (ha : 0 < α)
    (hi : Tendsto (fun i => impulse p m x τ (N i) (e i)) atTop (𝓝 (lower p 2 w))) :
    Tendsto (fun i => transitory ip m x τ (N i) (e i) α w (s/e i)) atTop (𝓝 0) := by
  have hm := ((Curvature.frequency_limit ip.rp.fc.fb.hL).comp hn).atTop_mul_const hs
  have hh := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)).const_mul (major ip)
  have hh' := hh.add (start_limit ip hn ha hi)
  rw [mul_zero,zero_add] at hh'
  refine hh'.congr' ?_
  filter_upwards [he] with i hi'
  simp only [Function.comp_def,transitory,Injection.envelope]
  rw [show -(μ p (N i) * e i) * (s / e i) = -(μ p (N i)*s) by field_simp]

end FoldExit.Deep
