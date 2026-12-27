module

public import Solution.Positive.PairStability

@[expose] public section

/-! # Gronwall propagation of a field difference on a common interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Positive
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
variable {lam : Option ℝ} {hl : 0 < p.L}
open FoldExit.Relaxation
variable {d₁ d₂ T₀ T₁ d₀ : ℝ} {a₀ b₀ : Input} {r₀ : Run}
  {Y₁ Y₂ F₀ G₀ : ℝ → Input} {A₀ A₁ : ℝ → Input →L[ℝ] Input}

def cost (L T M δ r : ℝ) := Real.exp (L*T)*(δ+r*M+T*(δ+r*M))

lemma cost_limit {q : ℕ → ℝ} (he : Tendsto e atTop (𝓝 a)) (hd : Tendsto q atTop (𝓝 0))
    (L T M : ℝ) :
    Tendsto (fun i => cost L T M (q i) (relative (e i) a)) atTop (𝓝 0) := by
  have hh := hd.add ((relative_limit he).mul_const M)
  simpa only [cost,mul_zero,zero_mul,add_zero] using
    (hh.add (hh.const_mul T)).const_mul (Real.exp (L*T))

theorem PairMild.stability (P : PairMild p ε s T x F₀ Y₁) (Q : PairMild p a s T y G₀ Y₂)
    (hl : 0 < L) (hT : T-s ≤ T₀) (hy : ‖y‖ ≤ M)
    (hg : ∀ t ∈ Icc s T, ‖G₀ t‖ ≤ M) (hd : ‖x-y‖ ≤ δ)
    (hb : ∀ t ∈ Icc s T, ‖F₀ t-G₀ t‖ ≤ δ+L*‖Y₁ t-Y₂ t‖) (ht : t ∈ Icc s T) :
    ‖Y₁ t-Y₂ t‖ ≤ cost L T₀ M δ (relative ε a) := by
  let c := δ + relative ε a*M
  have hr := relative_nn ε Q.pos
  have hm := (norm_nonneg _).trans hy
  have hδ := (norm_nonneg _).trans hd
  have h₀ : 0 ≤ T₀ := (sub_nonneg.mpr P.time).trans hT
  have hc : 0 ≤ c := add_nonneg hδ (mul_nonneg hr hm)
  have hgap (r : ℝ) (hr' : r ∈ Icc s T) :
      ‖F₀ r-G₀ r‖ + relative ε a * ‖G₀ r‖ ≤ c+L*‖Y₁ r-Y₂ r‖ :=
    (add_le_add (hb _ hr') (mul_le_mul_of_nonneg_left (hg _ hr') hr)).trans_eq (add_right_comm _ _ _)
  let d := fun r => ‖Y₁ r-Y₂ r‖
  have hi (r : ℝ) (hr' : r ∈ Icc s T) :
      d r ≤ c+T₀*c+(∫ _ in s..r,(0:ℝ)) + L*∫ t in s..r, d t := by
    rw [intervalIntegral.integral_zero,add_zero]
    apply (P.gap Q hr' hgap).trans
    exact add_le_add (add_le_add (add_le_add hd (mul_le_mul_of_nonneg_left hy hr))
      (mul_le_mul_of_nonneg_right ((sub_le_sub hr'.2 (le_refl s)).trans hT) hc)) le_rfl
  have h := gronwall_forcing_exp P.time hl (show ContinuousOn d _ from (P.cont.sub Q.cont).norm)
    continuousOn_const hi t ht
  simp only [mul_zero,intervalIntegral.integral_zero,add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((sub_le_sub ht.2 (le_refl s)).trans hT) hl.le)) (add_nonneg hc (mul_nonneg h₀ hc)))

end FoldExit.Positive
