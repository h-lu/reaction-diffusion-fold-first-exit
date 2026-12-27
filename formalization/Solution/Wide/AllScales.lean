module

public import Solution.Wide.VanishingRates

public section

/-! # Removing the restriction on the relative size of the displacement and the delay -/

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

theorem Data.all_limit {f : Option ℝ → Exit} (P : Data p B m x ys A₀)
    (hg : Tendsto g atTop (𝓝[>] 0)) (hm : ∀ᶠ i in atTop, 0 ≤ μ₀ i)
    (hz : Tendsto (fun i => g i*μ₀ i) atTop (𝓝 0))
    (hu : ∀ (φ : ℕ → ℕ) (e : ℕ → ℝ), Tendsto φ atTop atTop → Fine e (g ∘ φ) →
      ∀ l, allowed l → approaches (fun i => e i*μ₀ (φ i)) l →
      Tendsto (quotient m x (ys ∘ φ) e (g ∘ φ)) atTop (𝓝 (f l)))
    (he : Tendsto e atTop (𝓝[>] 0)) (ha : allowed lam)
    (hr : approaches (fun i => e i*μ₀ i) lam) :
    Tendsto (quotient m x ys e g) atTop (𝓝 (f lam)) := by
  have hb : Tendsto (based p B m x ys g) atTop (𝓝 (f (some 0))) := by
    apply P.based_limit hg
    intro φ ε hφ hf hi
    apply hu φ ε hφ hf (some 0) (show (0:ℝ) ≤ 0 from le_rfl)
    exact squeeze_rate (C:=1) hf.eps (hφ.eventually hm) (hz.comp hφ)
      (hi.mono fun i h => by simpa only [one_mul] using h)
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  have hp : ∀ᶠ i in atTop, 0 < (g ∘ φ) i := (hg.comp hφ).eventually self_mem_nhdsWithin
  by_cases hf : Tendsto (fun i => (g ∘ φ) i/η ((e ∘ φ) i)^2) atTop (𝓝 0)
  · exact ⟨id,hu φ (e ∘ φ) hφ ⟨he.comp hφ,hp,hf⟩ lam ha (rates_subseq hr hφ)⟩
  obtain ⟨ψ,hψ,C,hc⟩ := coarser (he.comp hφ) hp hf
  have ht := hφ.comp hψ
  have h₁ := squeeze_rate (he.comp ht) (ht.eventually hm) (hz.comp ht)
    (hc.mono fun _ hi => hi.2)
  have h₂ := (P.subseq ht).wide (he.comp ht) (hψ.eventually hp) (hc.mono fun _ hi => hi.1)
  have h₃ := h₂.add (hb.comp ht)
  rw [zero_add] at h₃
  rw [rate_zero (rates_subseq hr ht) h₁]
  refine ⟨ψ,h₃.congr' (Eventually.of_forall fun i => ?_)⟩
  exact sub_add_cancel _ _

end FoldExit.Wide
