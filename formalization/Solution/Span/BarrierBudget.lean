module

public import Solution.Span.SpanCoordinates

@[expose] public section

/-! # Common constants for first contact with a pair of scalar barriers -/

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

def Bounds.widthX (B₀ : Bounds h a) := 3 + 2*B₀.K

def Bounds.meanX (B₀ : Bounds h a) :=
  B₀.C * B₀.widthX^2 + (μ p 1/8*(1+B₀.K)+B₀.remainder*B₀.widthX) + B₀.C

def Bounds.slowX (B₀ : Bounds h a) := B₀.L*B₀.widthX

lemma Bounds.widthX_one (B₀ : Bounds h a) : 1 ≤ B₀.widthX := by
  unfold widthX
  linarith only [B₀.surface.one]

lemma Bounds.widthX_pos (B₀ : Bounds h a) : 0 < B₀.widthX := one_pos.trans_le B₀.widthX_one

lemma Bounds.meanX_pos (B₀ : Bounds h a) : 0 < B₀.meanX := by
  have := B₀.widthX_pos
  have := B₀.remainder_pos
  have := one_pos.trans_le B₀.surface.one
  have := one_pos.trans_le B₀.rates.one
  have := mu_pos ip.rp.fc.fb.hL one_pos
  unfold meanX
  positivity

lemma Bounds.slowX_pos (B₀ : Bounds h a) : 0 < B₀.slowX := mul_pos B₀.hl B₀.widthX_pos

def Narrow (B₀ : Bounds h a) (ε : ℝ) := ReadyAt B₀ ε ∧ B₀.gain*ε*B₀.widthX ≤ 1

lemma Bounds.narrow (B₀ : Bounds h a) : ∀ᶠ ε in 𝓝[>] (0:ℝ), Narrow B₀ ε := by
  have ht : Tendsto (fun ε : ℝ => B₀.gain*ε*B₀.widthX) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul
      B₀.gain).mul_const B₀.widthX)
  filter_upwards [B₀.eventually,ht.eventually (gt_mem_nhds one_pos)] with _ h₁ h₂
  exact ⟨h₁,h₂.le⟩

structure Room (ε σ A D : ℝ) : Prop where
  floor : σ < D
  order : D ≤ A
  square : A^2 ≤ D
  drift : ε*A ≤ D

lemma Slab.improve_fast (P : Slab h a ε r q δ s T) (he : Narrow B₀ ε)
    (hd : Fields p 2 (ux r q δ s) (vx r q δ s) σ)
    (H₀ : Sustained p r q δ s T (B₀.widthX*A)) (ht : t ∈ Icc s T)
    (ha : σ < A) (hu : |ax r q δ t| ≤ A) (hv : ‖vx r q δ t‖ ≤ A) :
    ‖ux r q δ t‖ < B₀.widthX*A := by
  have hk := one_pos.trans_le B₀.surface.one
  have hp := hd.fast.nn.trans_lt ha
  have hx := P.decay he.1 H₀ ht
  have hh := (mul_le_of_le_one_left (norm_nonneg _) (decay_le p ht.1)).trans
    ((P.initial he.1 hd).trans (mul_le_mul_of_nonneg_left ha.le (by positivity)))
  have hg : B₀.gain*(ε*(B₀.widthX*A)) ≤ A := by
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_of_le_one_left hp.le he.2
  refine (P.reconstruct he.1 ht hu hv).trans_lt
    ((add_le_add (hx.trans (add_le_add hh hg)) le_rfl).trans_lt ?_)
  unfold Bounds.widthX
  linarith only [hp]

end FoldExit.Span
