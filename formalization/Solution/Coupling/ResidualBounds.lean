module

public import Solution.Coupling.SubtractedFlow

@[expose] public section

/-! # Coupled estimates for the subtracted chord in a negative Sobolev norm -/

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

def entrance (p : Model) (k : ℕ) (x y : Input) (σ : ℝ) :=
  ‖lower p k (σ⁻¹ • initialV p x y)‖

structure Bounds (h : Setup ip B m E b θ I) (x y : Input) (σ : ℝ) (k : ℕ) (L : ℝ)
    (P : Layer p) (D : Trial p ε T w) (R : ℝ → ℝ) : Prop where
  lip : 0 ≤ L
  live : Motion h x y ε T
  layer : Admissible P T
  residual : Majorant T R
  fast : ∀ t ∈ Icc 0 T, ∃ z, admissibleFactor p k (dissipation p B.b) L z ∧
    ‖lower p k (forceGap P D m x y σ t - (-dissipation p B.b) • fastGap P D m x y σ t -
      mulX p z (fastGap P D m x y σ t))‖ ≤
      L * Convolution.component p k (D.errV m x y σ) t + R t
  slow : ∀ t ∈ Icc 0 T, ‖lower p k (driftGap P D m x y σ t)‖ ≤
      L * (Convolution.component p k (fastGap P D m x y σ) t +
        Convolution.component p k (D.errV m x y σ) t) + R t

lemma Bounds.driven (H : Bounds h x y σ k L P D R) :
    Driven p k (dissipation p B.b) L T (fastInit p D x y σ)
      (fastGap P D m x y σ) (forceGap P D m x y σ)
      (fun t => L*Convolution.component p k (D.errV m x y σ) t + R t) := by
  obtain ⟨hu,hc⟩ := fast_eq H.live H.layer D σ
  exact ⟨ip.rp.fc.fb.hL,h.W.slope,H.lip,H.live.time,hu,hc,
    ((majorant_norm (D.contV H.live σ) p k).left H.lip).plus H.residual,H.fast⟩

lemma Bounds.remainder (H : Bounds h x y σ k L P D R) (ht : t ∈ Icc 0 T) :
    ‖lower p k (advance p ε (driftGap P D m x y σ) t)‖ ≤
      L * sizeSum p k ε T (fastGap P D m x y σ) (D.errV m x y σ) + mass ε T R := by
  have hu := majorant_norm H.driven.fast.2.1 p k
  have hv := majorant_norm (D.contV H.live σ) p k
  have hz := (hu.plus hv).left H.lip
  refine (advance_le H.live.param.1.le ht (slow_cont H.live H.layer D σ) (hz.plus H.residual)
    (fun s hs => H.slow s ⟨hs.1,hs.2.trans ht.2⟩)).trans_eq ?_
  rw [mass_add _ H.live.time hz H.residual,mass_left,mass_add _ H.live.time hu hv]
  rfl

end FoldExit.Coupling
