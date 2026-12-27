module

public import Solution.Wide.TrialParameter

public section

/-! # Recovering the reduced secant from the small-displacement response -/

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

theorem Data.based_limit (P : Data p B m x ys A₀) (hg : Tendsto g atTop (𝓝[>] 0))
    (hu : ∀ (φ : ℕ → ℕ) (e : ℕ → ℝ), Tendsto φ atTop atTop → Fine e (g ∘ φ) →
      (∀ᶠ i in atTop, e i ≤ g (φ i)) →
      Tendsto (quotient m x (ys ∘ φ) e (g ∘ φ)) atTop (𝓝 a₀)) :
    Tendsto (based p B m x ys g) atTop (𝓝 a₀) := by
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  choose ψ hψ ε hε hr hd using (P.subseq hφ).pick (hg.comp hφ)
  have ht := tendsto_atTop_mono hψ tendsto_id
  have hp := hφ.comp ht
  have hg' := (tendsto_nhdsWithin_iff.mp hg).1.comp hp
  have he : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun i => (hε i).1.le) (fun i => (hε i).2) hg',
      Eventually.of_forall fun i => (hε i).1⟩
  have hr' : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hf : Fine ε (g ∘ φ ∘ ψ) :=
    ⟨he,(hg.comp hp).eventually self_mem_nhdsWithin,
      hr'.congr' (Eventually.of_forall fun i => (hr i).symm)⟩
  have hh := hu _ ε hp hf (Eventually.of_forall fun i => (hε i).2)
  have h₁ : Tendsto (fun i => quotient m x (ys ∘ φ ∘ ψ) ε (g ∘ φ ∘ ψ) i -
      based p B m x ys g (φ (ψ i))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hd hr')
  refine ⟨ψ,?_⟩
  have h₂ := hh.sub h₁
  rw [sub_zero] at h₂
  exact h₂.congr' (Eventually.of_forall fun _ => sub_sub_cancel _ _)

end FoldExit.Wide
