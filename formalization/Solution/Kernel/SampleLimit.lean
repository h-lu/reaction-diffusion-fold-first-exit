module

public import Solution.Kernel.ImpulseCap

@[expose] public section

/-! # A local response with both fast and slow sources -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kernel
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Recovery MeasureTheory
variable {p : Model} {s t T a b c d L γ ε τ K C M r z : ℝ} {u v w : X}
  {U V W f g : ℝ → X} {A B D : ℝ → X →L[ℝ] X}
  {i j k : ℕ} {x y e h : ℕ → ℝ} {ξ η : ℕ → X} {α β : ℕ → ℝ → X →L[ℝ] X}
variable {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X} {l : ℕ → ℝ}

def limitValue (p : Model) (a₁ b₁ : ℝ → ℝ → X →L[ℝ] X) (f g : ℝ → X) (r : ℝ) :=
  g r + future p (a₁ r) (b₁ r) (f r)

structure Sample (γ K : ℝ) (e l : ℕ → ℝ) (α β : ℕ → ℝ → X →L[ℝ] X)
    (F G : ℕ → ℝ → X) (a₁ b₁ : ℝ → ℝ → X →L[ℝ] X) (f g : ℝ → X) : Prop where
  scale : Scaling e l
  fast : ∀ᶠ i in atTop, Stable γ (α i)
  obs : ∀ᶠ i in atTop, Observer K (β i)
  control : ∃ C > (0:ℝ), ∀ᶠ i in atTop, Envelope C (F i) ∧ Envelope C (G i)
  stable : ∀ r > (0:ℝ), Stable γ (a₁ r)
  measure : ∀ r > (0:ℝ), Observer K (b₁ r)
  coeff : ∀ r > (0:ℝ), LocalLimit (fun i t => α i (r/l i+t)) (a₁ r)
  observe : ∀ r > (0:ℝ), Tests (fun i t => β i (r/l i+t)) (b₁ r)
  fast_source : ∀ r > (0:ℝ), Tendsto (fun i => F i r) atTop (𝓝 (f r))
  slow_source : ∀ r > (0:ℝ), Tendsto (fun i => G i r) atTop (𝓝 (g r))

lemma Sample.point (H : Sample γ K e l α β F G a₁ b₁ f g) (p : Model)
    (hs : 0 < s) (hr : 0 < r) :
    Tendsto (fun i => sampled p (α i) (β i) (e i) (l i) (s/e i) (F i) (G i) r)
      atTop (𝓝 (heatCLM p s hs.le (limitValue p a₁ b₁ f g r))) := by
  have h₁ := injected_limit (x:=fun i => r/l i) (y:=fun i => s/e i)
    (H.stable r hr) H.fast (H.coeff r hr)
    (H.obs.mono fun i hi => hi.received p (e i) (s/e i))
    (received_limit H.scale hs p (H.observe r hr))
    (H.fast_source r hr) (H.scale.remaining hs r) p
  rw [future_after (H.stable r hr) (H.measure r hr)] at h₁
  have h₂ := H.scale.lag s r 0
  simp only [add_zero] at h₂
  have h₃ := propagate_limit p hs.le h₂ (H.slow_source r hr)
  rw [limitValue,map_add]
  exact h₃.add h₁

end FoldExit.Kernel
