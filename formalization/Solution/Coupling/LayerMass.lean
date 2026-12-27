module

public import Solution.Coupling.TransientSource

@[expose] public section

/-! # Decay of the slow transient on a fixed slow interval -/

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

structure Captured (p : Model) (e : ℕ → ℝ) (τ : ℝ) (layers : ℕ → Layer p) (w : X) : Prop where
  regular : ∀ᶠ i in atTop, Admissible (layers i) (τ/e i)
  point : ∀ s ∈ Ioc 0 τ,
    Tendsto (fun i => gap (layers i) (e i) w (s/e i)) atTop (𝓝 0)
  integral : Tendsto (fun i => mass (e i) (τ/e i) (gap (layers i) (e i) w)) atTop (𝓝 0)

theorem capture (H : Sample γ K e l P₁ P₂ F G a₁ b₁ f g) (p : Model) (ht : 0 < τ) :
    Captured p e τ (fun i => layer p (P₁ i) (P₂ i) (e i) (l i) (F i) (G i))
      (total p a₁ b₁ f g) := by
  let w := total p a₁ b₁ f g
  let P := fun i => layer p (P₁ i) (P₂ i) (e i) (l i) (F i) (G i)
  obtain ⟨C,hC,hb⟩ := H.control
  have hr : ∀ᶠ i in atTop, Admissible (P i) (τ/e i) := by
    filter_upwards [H.fast,H.obs,hb] with i ha h₁ hi
    exact sampled_layer ha h₁ p _ _ _ hi.1.cont hi.2.cont
  have hp : ∀ s ∈ Ioc 0 τ, Tendsto (fun i => gap (P i) (e i) w (s/e i)) atTop (𝓝 0) := by
    intro s hs
    refine (tendsto_iff_norm_sub_tendsto_zero.mp (H.transport p hs.1)).congr' ?_
    filter_upwards [H.scale.positive] with i he
    rw [gap,mul_div_cancel₀ _ he.ne']
    rfl
  refine ⟨hr,hp,Relaxation.mass_limit (C:=cap γ K C+‖w‖) ht ?_ hp⟩
  filter_upwards [H.fast,H.obs,H.scale.pos,H.scale.positive,hb,hr] with i ha h₁ hl he hi h₃
  refine ⟨he,h₃.gap (div_pos ht he).le he _,fun t h => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add
    (mixed_bound ha h₁ p he hl hi.1 hi.2 hC.le h.1) (norm_heat_le p (mul_nonneg he.le h.1) _))

end FoldExit.Coupling
