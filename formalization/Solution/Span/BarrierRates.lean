module

public import Solution.Span.BarrierBudget

@[expose] public section

/-! # Scalar and slow rates at a candidate first contact -/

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
  {u v w z u₀ v₀ u' v' : X} {U V f g : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}

lemma Slab.mean_test (P : Slab h a ε r q δ s T) (he : Narrow B₀ ε)
    (hd : Fields p 2 (ux r q δ s) (vx r q δ s) σ)
    (H₀ : Sustained p r q δ s T (B₀.widthX*A)) (ht : t ∈ Icc s T)
    (hs : Room ε σ A D) (hv : ‖vx r q δ t‖ ≤ D) :
    ∃ d, HasDerivWithinAt (ax r q δ) d (Iic t) t ∧
      |d-slopeAt ip r t * ax r q δ t| ≤ B₀.meanX*D := by
  obtain ⟨d,h₁,h₂⟩ := P.mean he.1 H₀ ht
  have hk := one_pos.trans_le B₀.surface.one
  have hc := one_pos.trans_le B₀.rates.one
  have hy := B₀.remainder_pos
  have hw := B₀.widthX_pos
  have hμ := mu_pos ip.rp.fc.fb.hL one_pos
  have hh := (mul_le_of_le_one_left (norm_nonneg _) (decay_le p ht.1)).trans
    ((P.initial he.1 hd).trans (mul_le_mul_of_nonneg_left hs.floor.le (by positivity)))
  have hg : ε*(B₀.widthX*A) ≤ B₀.widthX*D := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs.drift hw.le
  have hb := ((P.first _ ht).normal he.1 _).trans (mul_le_mul_of_nonneg_left hv hc.le)
  refine ⟨d,h₁,?_⟩
  have hz := abs_add_le (d-slopeAt ip r t * ax r q δ t-normalAt ip r t (vx r q δ t))
    (normalAt ip r t (vx r q δ t))
  rw [sub_add_cancel] at hz
  refine (hz.trans (add_le_add h₂ hb)).trans ?_
  rw [Bounds.meanX,add_mul,add_mul,add_mul,mul_pow,mul_assoc B₀.C,mul_assoc (μ p 1/8),
    mul_assoc B₀.remainder]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs.square (sq_nonneg _)) hc.le) (add_le_add
    (mul_le_mul_of_nonneg_left hh (by positivity)) (mul_le_mul_of_nonneg_left hg hy.le))) le_rfl

structure Fence (B₀ : Bounds h a) (ε σ : ℝ) (r : Run) (s T : ℝ) (α β : ℝ → ℝ) : Prop where
  small : Narrow B₀ ε
  inc : MonotoneOn α (Icc s T)
  size : ∀ t ∈ Icc s T, Room ε σ (α t) (β t)
  slow : ∀ t ∈ Icc s T, ∃ d, HasDerivAt β d t ∧ ε*(B₀.slowX*α t) < d
  mean : ∀ t ∈ Icc s T, ∃ d, HasDerivAt α d t ∧ slopeAt ip r t*α t+B₀.meanX*β t < d

end FoldExit.Span
