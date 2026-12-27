module

public import Solution.Positive.PairEvolution

@[expose] public section

/-! # Weighted integral estimate for the positive parameter variation -/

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

lemma half_bound (hl : 0 < L) (hd : 0 ≤ D) (t : ℝ) :
    Real.exp (-(2*L)*t) * (∫ s in (0:ℝ)..t, L*(Real.exp (2*L*s)*D)) ≤ 1/2*D := by
  have h₁ : 2*L ≠ 0 := by positivity
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_left Real.exp h₁,mul_zero,
    smul_eq_mul,integral_exp,Real.exp_zero,neg_mul,Real.exp_neg]
  have he := Real.exp_pos (2*L*t)
  calc
    _ ≤ (Real.exp (2*L*t))⁻¹ * (L*((2*L)⁻¹*Real.exp (2*L*t)*D)) := by
      gcongr
      exact sub_le_self _ zero_le_one
    _ = _ := by field_simp

def integrate (p : Model) (ε : ℝ) (x : Input) (F₀ : ℝ → Input) (t : ℝ) :=
  pairHeat p ε (t-0) x + ∫ r in (0:ℝ)..t, pairHeat p ε (t-r) (F₀ r)

lemma iteration_gap (p : Model) (he : 0 ≤ ε) (hl : 0 < L) (hd : 0 ≤ D)
    (hf : ContinuousOn F₀ (Icc 0 T)) (hg : ContinuousOn G₀ (Icc 0 T))
    (hb : ∀ r ∈ Icc 0 T, ‖F₀ r-G₀ r‖ ≤ L*(Real.exp (2*L*r)*D))
    (ht : t ∈ Icc 0 T) (x : Input) :
    Real.exp (-(2*L)*t) * ‖integrate p ε x F₀ t - integrate p ε x G₀ t‖ ≤ 1/2*D := by
  rw [integrate,integrate,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub
    (pair_integrable p he hf ht) (pair_integrable p he hg ht)]
  apply le_trans _ (half_bound hl hd t)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
    ((show Continuous (fun r => L*(Real.exp (2*L*r)*D)) by fun_prop).intervalIntegrable _ _)
  filter_upwards with r hr
  exact (pair_contraction p he (sub_nonneg.mpr hr.2) _ _).trans (hb _ ⟨hr.1.le,hr.2.trans ht.2⟩)

end FoldExit.Positive
