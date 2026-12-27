module

public import Solution.Relaxation.GeneratedLimit

public section

/-! # Convergence to the lower branch at a fixed interior time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Relaxation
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
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}
variable {seqU : ℕ → ℝ → X}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m}
variable {Ref : Reference p τ w}

lemma strip_limit (P : ∀ᶠ i in atTop, Motion h x (ys i) (e i) (τ/e i))
    (he : Tendsto e atTop (𝓝[>] (0:ℝ))) (hs : s ∈ Ioc 0 τ)
    (ht : τ ≤ B.b/2) (W : Sensitivity.Domain ip B m) (hv : Member W (down p x.2)) :
    let v := (contact p 0 m x).path s
    Tendsto (fun i => (m.run 0 (e i) x).u (s/e i)) atTop (𝓝 ((graph ip).lower v)) ∧
    Tendsto (fun i => (m.run 0 (e i) x).v (s/e i)) atTop (𝓝 v) := by
  let v := (contact p 0 m x).path s
  have h₀ := h.H.hb.1
  have hs' : s ∈ Ico 0 (contact p 0 m x).T :=
    ⟨hs.1.le,(hs.2.trans ht).trans_lt ((by linarith only [h₀] : B.b/2 < 3*B.b/4).trans_le hv.window.lo)⟩
  have h₁ := he.mono_right nhdsWithin_le_nhds
  have h₂ := (h₁.const_mul h.S.V)
  rw [mul_zero] at h₂
  have h₃ := ((exp_limit (mul_pos (Real.sqrt_pos.mpr h₀) hs.1) he).mul_const (B.ρ/4)).add
    (h₁.const_mul h.S.W)
  rw [mul_zero,zero_mul,add_zero] at h₃
  have hstrip : ∀ᶠ i in atTop, let r := m.run 0 (e i) x
      ‖r.u (s/e i)-(graph ip).lower (r.v (s/e i))‖ ≤
        Real.exp (-(Real.sqrt B.b*s/e i))*(B.ρ/4) + h.S.W*e i ∧
      ‖r.v (s/e i)-v‖ ≤ h.S.V*e i := by
    filter_upwards [P] with i hi
    have hmem := stretched_mem hi.param.1 (Ioc_subset_Icc_self hs)
    have hx := (h.H.entry 0 x hi.base _ hi.param).strip (t:=s/e i)
      ⟨hmem.1,hmem.2.trans hi.live.1⟩ (by rw [mul_div_cancel₀ _ hi.param.1.ne']; exact hs.2.trans ht)
    rw [mul_div_cancel₀ _ hi.param.1.ne',neg_mul,← mul_div_assoc (Real.sqrt B.b)] at hx
    exact hx.2.2
  have hv' : Tendsto (fun i => (m.run 0 (e i) x).v (s/e i)) atTop (𝓝 v) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hstrip.mono fun _ hi => hi.2) h₂)
  refine ⟨?_,hv'⟩
  have hc := lower_continuous W.chart (hv.red.2.2.1 _ (Ico_subset_Icc_self hs'))
    (hv.red.2.2.2.2.1 _ hs')
  have hd := hc.tendsto.comp hv'
  have hu : Tendsto (fun i => (m.run 0 (e i) x).u (s/e i) -
      (graph ip).lower ((m.run 0 (e i) x).v (s/e i))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hstrip.mono fun _ hi => hi.1) h₃)
  simpa only [Function.comp_def,sub_add_cancel,zero_add,contact,orbit] using hu.add hd

end FoldExit.Relaxation
