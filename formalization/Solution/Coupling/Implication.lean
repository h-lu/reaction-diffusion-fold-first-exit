module

public import Solution.Coupling.InitialTerms

public section

/-! # A sufficient short-interval estimate for an actual weak response -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Coupling
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.LocalFlow FoldExit.Tails FoldExit.Dual FoldExit.Leakage
open FoldExit.Span FoldExit.Shift FoldExit.Sensitivity FoldExit.Injection
open FoldExit.Deep FoldExit.Kick FoldExit.Kernel FoldExit.Convolution MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {W : Sensitivity.Domain ip B m} {r : Run}
  {u v w z u₀ v₀ : X} {U V f g : ℝ → X} {R S : ℝ → ℝ}
  {e l h₁ : ℕ → ℝ} {ys : ℕ → Input} {N : ℕ → ℕ} {fast : Bool}
  {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X}
  {P₁ P₂ : ℕ → ℝ → X →L[ℝ] X}
variable {P : Layer p} {layers : ℕ → Layer p} {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}

theorem trace_of_bounds (P : Base h x j α fast) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0))
    (hy : ys = waves p fast x j α ∘ N) (hs : h₁ = unitSeq p fast d α N e)
    (ht : τ ∈ Ioc 0 θ) (hsmall : ∃ n, Cut p L n ∧
      τ * feedback (Deep.gain p n (depth p d) (dissipation p B.b)) L ≤ 1/2)
    (hw : w = QCLM u)
    (hc : Captured p e τ layers w)
    (hb : ∀ᶠ i in atTop, Bounds h x (ys i) (h₁ i) (depth p d) L (layers i) (tr i) (err i))
    (hi : Tendsto (fun i => e i * ‖(tr i).ξ 0‖) atTop (𝓝 0))
    (hr : Tendsto (fun i => mass (e i) (τ/e i) (err i)) atTop (𝓝 0))
    (hv : Tendsto (fun i => (tr i).η (τ/2/e i)) atTop (𝓝 (R₁.path w (τ/2)))) :
    Trace h x ys e h₁ R₁ u := by
  subst ys
  obtain ⟨hu,hv'⟩ := initial_terms P.pos hn (P.live hn he ht) hs hi
  have H : Comparison h x (waves p fast x j α ∘ N) e h₁ (depth p d) L τ w layers tr err :=
    ⟨ht.1,hsmall,hc,hb,hu,hv',hr⟩
  refine ⟨τ/2,half_pos ht.1,(mul_div_cancel₀ _ two_ne_zero).trans_le ht.2,depth p d,?_⟩
  rw [← hw]
  exact H.snapshot ⟨half_pos ht.1,(half_lt_self ht.1).le⟩ hv

end FoldExit.Coupling
