module

public import Solution.Wide.DelayComparison

@[expose] public section

/-! # Cancellation of common delay for displacements comparable to or larger than the delay -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wide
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
open FoldExit.Span FoldExit.Shift FoldExit.Match FoldExit.Sensitivity FoldExit.Relaxation
variable {W : Sensitivity.Domain ip B m} {H : ℕ} {N φ ψ : ℕ → ℕ} {ys : ℕ → Input} {e g ξ μ₀ : ℕ → ℝ}
variable {lam : Option ℝ} {hl : 0 < p.L} {F₀ : ℕ → Input → Exit} {τ E' : ℝ} {A₀ : Airy} {a₀ b₀ : Exit}

structure Data (p : Model) (B : Box) (m : Family) (x : Input) (ys : ℕ → Input) (A : Airy) : Prop where
  series : ∃ E > (0:ℝ), ∃ F, expansion p B m A F E
  base : x ∈ ball p B
  perturbed : ∀ᶠ i in atTop, ys i ∈ ball p B
  continuous : Tendsto (coefficient p B m A ∘ ys) atTop (𝓝 (coefficient p B m A x))

lemma Data.subseq (P : Data p B m x ys A₀) (hφ : Tendsto φ atTop atTop) :
    Data p B m x (ys ∘ φ) A₀ :=
  ⟨P.series,P.base,hφ.eventually P.perturbed,P.continuous.comp hφ⟩

theorem Data.wide (P : Data p B m x ys A₀) (he : Tendsto e atTop (𝓝[>] 0))
    (hg : ∀ᶠ i in atTop, 0 < g i) (hC : ∀ᶠ i in atTop, η (e i)^2 ≤ C*g i) :
    Tendsto (fun i => quotient m x ys e g i-based p B m x ys g i) atTop (𝓝 0) := by
  obtain ⟨E,hE,F,hr⟩ := P.series
  have hy := offset_limit hr hE he P.perturbed P.continuous
  have hx := offset_limit (ys:=fun _ => x) (a₀:=coefficient p B m A₀ x) hr hE he
    (Eventually.of_forall fun _ => P.base) tendsto_const_nhds
  have h₁ := (hy.sub hx).norm.const_mul C
  rw [sub_self,norm_zero,mul_zero] at h₁
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₁)
  filter_upwards [he.eventually self_mem_nhdsWithin,hg,hC] with i hi hg' hC'
  rw [quotient,based,offset_difference (show 0 < e i from hi),norm_smul,
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hg'.le)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hg').mpr hC') (norm_nonneg _)

end FoldExit.Wide
