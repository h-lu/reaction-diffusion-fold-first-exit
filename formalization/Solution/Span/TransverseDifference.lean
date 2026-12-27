module

public import Solution.Span.SpanConstants

@[expose] public section

/-! # Normal contraction for two PDE trajectories with different clocks -/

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

def residualX (ip : IncomingParams p) (r q : Run) (δ t : ℝ) :=
  remPath ip q (t+δ) - remPath ip r t

def Bounds.cost (B₀ : Bounds h a) := changeCost B₀.op.Fbound B₀.Y B₀.K B₀.L 0

lemma Bounds.cost_pos (B₀ : Bounds h a) : 0 < B₀.cost := by
  have := B₀.op.hF
  have := one_pos.trans_le B₀.one
  have := one_pos.trans_le B₀.surface.one
  have := B₀.hl
  unfold cost changeCost
  positivity

lemma Slab.continuous (P : Slab h a ε r q δ s T) :
    ContinuousOn (residualX ip r q δ) (Icc s T) := by
  obtain ⟨_,X⟩ := (P.first _ (left_mem_Icc.mpr P.order)).equation
  obtain ⟨_,Y'⟩ := (P.second _ (left_mem_Icc.mpr P.order)).equation
  exact ((rem_continuous Y').comp (continuousOn_id.add continuousOn_const)
    (fun _ ht => (P.second _ ht).clock)).sub ((rem_continuous X).mono fun _ ht =>
      (P.first _ ht).clock)

lemma Slab.test (P : Slab h a ε r q δ s T) (he : ReadyAt B₀ ε)
    (H₀ : Sustained p r q δ s T A) (ht : t ∈ Icc s T) :
    ∃ d, HasDerivWithinAt (residualX ip r q δ) d (Iic t) t ∧
      inner ℝ d (residualX ip r q δ t) ≤ -(μ p 1/2)*‖residualX ip r q δ t‖^2 +
        B₀.cost*(ε*A)*‖residualX ip r q δ t‖ := by
  have h₁ := (P.second _ ht).geometry he
  have h₂ := (P.first _ ht).geometry he
  obtain ⟨u⟩ := (P.second _ ht).motion he
  obtain ⟨v⟩ := (P.first _ ht).motion he
  obtain ⟨U,hu,hl⟩ := h₁.equation u.fast u.lapU u.slow
  obtain ⟨V,hv,hl'⟩ := h₂.equation v.fast v.lapU v.slow
  have hd := lap_subtract hl hl'
  rw [sub_sub_sub_comm U] at hd
  refine ⟨_,(offset_deriv hu).sub hv,normal_energy ?_ hd ?_⟩
  · exact sub_eq_zero.mpr (h₁.mean.trans h₂.mean.symm)
  obtain ⟨hf,hs⟩ := H₀.2 _ ht
  have hx := h₁.forcing_change (n:=0) (M:=0) h₂ B₀.surface B₀.op hf hs v.bound
    (B₀.velocity P H₀ ht u.lapV v.lapV) (by simp [high,proj_zero])
  exact hx.trans_eq (by unfold Bounds.cost changeCost residualX remPath; ring)

def decay (p : Model) (s t : ℝ) := Real.exp (-(μ p 1/2)*(t-s))

def Bounds.gain (B₀ : Bounds h a) := B₀.cost/(μ p 1/2)

lemma Bounds.gain_pos (B₀ : Bounds h a) : 0 < B₀.gain :=
  div_pos B₀.cost_pos (half_pos (mu_pos ip.rp.fc.fb.hL one_pos))

lemma Slab.decay (P : Slab h a ε r q δ s T) (he : ReadyAt B₀ ε)
    (H₀ : Sustained p r q δ s T A) (ht : t ∈ Icc s T) :
    ‖residualX ip r q δ t‖ ≤ Span.decay p s t * ‖residualX ip r q δ s‖ +
      B₀.gain*(ε*A) := by
  have hd := mul_nonneg B₀.cost_pos.le (mul_nonneg P.eps.le H₀.1.fast.nn)
  have hx : ∀ x ∈ Ioc s t, ∃ d, HasDerivWithinAt (residualX ip r q δ) d (Iic x) x ∧
      inner ℝ d (residualX ip r q δ x-0) ≤ -(μ p 1/2)*‖residualX ip r q δ x-0‖^2 +
        B₀.cost*(ε*A)*‖residualX ip r q δ x-0‖ := by
    simp only [sub_zero]
    exact fun _ hu => P.test he H₀ ⟨hu.1.le,hu.2.trans ht.2⟩
  have hh := normal_decay ip.rp.fc.fb.hL ht.1 hd (P.cut ht).continuous hx
  rwa [sub_zero,sub_zero,← div_mul_eq_mul_div] at hh

end FoldExit.Span
