module

public import Solution.Coupling.ResidualBounds

@[expose] public section

/-! # Closing the forced fast and slow estimates on a short slow interval -/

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

def transient (P : Layer p) (k : ℕ) (ε T : ℝ) (x y : Input) (σ : ℝ)
    (w : X) (R : ℝ → ℝ) (t : ℝ) :=
  gap P ε w t + (entrance p k x y σ + mass ε T R)

lemma Bounds.linked (H : Bounds h x y σ k L P D R) :
    Linked p k ε T (dissipation p B.b) L (fastInit p D x y σ)
      (fastGap P D m x y σ) (D.errV m x y σ) (forceGap P D m x y σ)
      R (transient P k ε T x y σ w R) := by
  have he := H.live.param.1
  refine ⟨he,D.contV H.live σ,H.residual,(H.layer.gap H.live.time he w).plus
    ⟨continuousOn_const,fun _ _ => add_nonneg (norm_nonneg _)
      (mass_nn he.le H.live.time H.residual)⟩,H.driven,?_⟩
  intro t ht
  rw [slow_eq H.live H.layer D σ ht,map_add,map_add]
  have hx := mul_nonneg he.le ht.1
  rw [lower_heat _ _ hx]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_heat_le p hx _) (show _ ≤ gap P ε w t from ?_))) (H.remainder ht)).trans_eq ?_)
  · exact (Correction.lower_antitone p (Nat.zero_le k) _).trans
      (by rw [lower_zero]; exact le_rfl)
  change entrance p k x y σ + gap P ε w t + (_ + _) = _
  unfold transient sizeSum
  ring

lemma Bounds.point (H : Bounds h x y σ k L P D R) (hn : Cut p L n)
    (hs : ε*T * feedback (Deep.gain p n k (dissipation p B.b)) L ≤ 1/2) (ht : t ∈ Icc 0 T) :
    ‖lower p k (D.errV m x y σ t)‖ ≤ transient P k ε T x y σ w R t +
      L * budget p k ε T (Deep.gain p n k (dissipation p B.b)) L (fastInit p D x y σ) R
        (transient P k ε T x y σ w R) :=
  H.linked.pointwise hn hs ht

end FoldExit.Coupling
