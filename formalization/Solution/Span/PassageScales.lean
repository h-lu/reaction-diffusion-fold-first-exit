module

public import Solution.Span.InnerModulus

@[expose] public section

/-! # Uniform smallness tests for displacements below the delay scale -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Span
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}

structure Fine (e g : ℕ → ℝ) : Prop where
  eps : Tendsto e atTop (𝓝[>] (0:ℝ))
  pos : ∀ᶠ i in atTop, 0 < g i
  ratio : Tendsto (fun i => g i/η (e i)^2) atTop (𝓝 0)

lemma Fine.scale (P : Fine e g) (hC : 0 < C) : Fine e (fun i => C*g i) := by
  refine ⟨P.eps,P.pos.mono (fun _ hi => mul_pos hC hi),?_⟩
  simpa only [mul_div_assoc,mul_zero] using P.ratio.const_mul C

lemma Fine.positive (P : Fine e g) : ∀ᶠ i in atTop, 0 < e i :=
  P.eps.eventually self_mem_nhdsWithin

lemma Fine.limit (P : Fine e g) : Tendsto g atTop (𝓝 0) := by
  have hi := P.ratio.mul ((eta_at_zero.comp P.eps).pow 2)
  rw [zero_mul] at hi
  exact hi.congr' (P.positive.mono fun i he => div_mul_cancel₀ _ (pow_ne_zero _
    (eta_positive he).ne'))

lemma Fine.smaller (P : Fine e g) : Tendsto (fun i => g i/η (e i)) atTop (𝓝 0) := by
  have hi := P.ratio.mul (eta_at_zero.comp P.eps)
  rw [zero_mul] at hi
  apply hi.congr'
  filter_upwards [P.positive] with i he
  have := eta_positive he
  simp only [Function.comp_def]
  field_simp

lemma Fine.tests (P : Fine e g) (C : ℝ) :
    ∀ᶠ i in atTop, (C*g i/η (e i))^2 ≤ g i ∧ e i*(C*g i/η (e i)) ≤ g i := by
  have h₁ := P.ratio.const_mul (C^2)
  have h₂ := ((eta_at_zero.comp P.eps).pow 2).mul_const C
  simp only [Function.comp_def,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_mul] at h₁ h₂
  filter_upwards [P.positive,P.pos,h₁.eventually (gt_mem_nhds one_pos),
    h₂.eventually (gt_mem_nhds one_pos)] with i he hg h₃ h₄
  have hp := eta_positive he
  refine ⟨?_,?_⟩
  · exact le_trans (le_of_eq (by field_simp : (C*g i/η (e i))^2 =
      C^2*(g i/η (e i)^2)*g i)) (mul_le_of_le_one_left hg.le h₃.le)
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left hg.le h₄.le)
  field_simp
  linear_combination - C*eta_cube he

lemma Fine.unit (P : Fine e g) : ∀ᶠ i in atTop, η (e i) ≤ 1 :=
  ((eta_at_zero.comp P.eps).eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le

lemma Fine.range (P : Fine e g) (d : FactorsX B₀) (hM : thresholdAt h a B₀.C ≤ M) (Z : ℝ) :
    ∀ᶠ i in atTop, IncomingRange d Z (e i) (g i) M := by
  filter_upwards [P.eps.eventually B₀.narrow,P.pos,P.tests d.cost] with i h₁ h₂ h₃
  exact ⟨h₁,h₂,hM,h₃.1,h₃.2⟩

end FoldExit.Span
