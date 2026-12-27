module

public import Solution.Coupling.ChordClosure

@[expose] public section

/-! # Vanishing integrated forcing of the comparison problem -/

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

structure Comparison (h : Setup ip B m E b θ I) (x : Input) (ys : ℕ → Input)
    (e h₁ : ℕ → ℝ) (k : ℕ) (L τ : ℝ) (w : X) (layers : ℕ → Layer p)
    (tr : ∀ i, Trial p (e i) (τ/e i) w) (err : ℕ → ℝ → ℝ) : Prop where
  time : 0 < τ
  small : ∃ n, Cut p L n ∧ τ * feedback (Deep.gain p n k (dissipation p B.b)) L ≤ 1/2
  captured : Captured p e τ layers w
  bounds : ∀ᶠ i in atTop, Bounds h x (ys i) (h₁ i) k L (layers i) (tr i) (err i)
  initial : Tendsto (fun i => e i * ‖lower p k (fastInit p (tr i) x (ys i) (h₁ i))‖) atTop (𝓝 0)
  slow : Tendsto (fun i => entrance p k x (ys i) (h₁ i)) atTop (𝓝 0)
  source : Tendsto (fun i => mass (e i) (τ/e i) (err i)) atTop (𝓝 0)

abbrev remainderSeq (p : Model) (k : ℕ) (x : Input) (ys : ℕ → Input)
    (e h₁ : ℕ → ℝ) (τ : ℝ) (w : X) (layers : ℕ → Layer p) (err : ℕ → ℝ → ℝ) (i : ℕ) :=
  transient (layers i) k (e i) (τ/e i) x (ys i) (h₁ i) w (err i)

lemma Comparison.vanish (H : Comparison h x ys e h₁ k L τ w layers tr err) (c : ℝ) :
    Tendsto (fun i => budget p k (e i) (τ/e i) c L (fastInit p (tr i) x (ys i) (h₁ i))
      (err i) (remainderSeq p k x ys e h₁ τ w layers err i)) atTop (𝓝 0) := by
  have hi := H.captured.integral.add ((H.slow.add H.source).const_mul τ)
  have hj := (((H.initial.add H.source).const_mul c).add
    (hi.const_mul (c*L+1))).const_mul 2
  simp only [add_zero,mul_zero] at hj
  refine hj.congr' (H.bounds.mono fun i hi => ?_)
  have hp := hi.live.param.1
  have hg := hi.layer.gap hi.live.time hp w
  dsimp only [budget,remainderSeq]
  unfold transient
  rw [mass_offset hi.live.time _ _ hg,mul_div_cancel₀ _ hp.ne']

end FoldExit.Coupling
