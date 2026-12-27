module

public import Solution.Span.ApproachWeights

@[expose] public section

/-! # Passage along the attracting branch up to a multiple of the inner scale -/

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
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}

lemma RangeX.root_deriv (g : RangeX d Z ε σ t) :
    HasDerivAt (root Z ε) (-ε/(2*root Z ε t)) t := by
  have hx : 0 < Z-ε*t := Real.sqrt_pos.mp g.root_pos
  have hd := (((hasDerivAt_id' t).const_mul ε).const_sub Z).sqrt hx.ne'
  exact hd.congr_deriv (by rw [mul_one]; rfl)

lemma RangeX.slow_deriv (g : RangeX d Z ε σ t) :
    HasDerivAt (vBar d Z ε σ) (ε*(d.W/2*vBar d Z ε σ t / root Z ε t)) t := by
  have hr := g.root_pos
  have hd := (((g.root_deriv.const_sub 1).const_mul d.W).exp).const_mul (2*σ)
  exact hd.congr_deriv (by unfold vBar; field_simp)

lemma RangeX.slow (g : RangeX d Z ε σ t) :
    ∃ u, HasDerivAt (vBar d Z ε σ) u t ∧ ε*(B₀.slowX*aBar d Z ε σ t) < u := by
  refine ⟨_,g.slow_deriv,mul_lt_mul_of_pos_left ?_ g.pos⟩
  rw [aBar,← mul_div_assoc,← mul_assoc]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right d.slow
    (g.initial.trans g.vSize.1)) g.root_pos

lemma RangeX.mean (g : RangeX d Z ε σ t)
    (hx : slopeAt ip r t ≤ -dampingRate B.b*root Z ε t) :
    ∃ u, HasDerivAt (aBar d Z ε σ) u t ∧
      slopeAt ip r t*aBar d Z ε σ t+B₀.meanX*vBar d Z ε σ t < u := by
  have hr := g.root_pos
  have hp := g.pos
  have hv := g.initial.trans g.vSize.1
  have hf := d.pos
  have hb := d.rate
  refine ⟨_,((g.slow_deriv.const_mul d.F).div g.root_deriv hr.ne'),
    lt_of_lt_of_le (b := (0:ℝ)) ?_ ?_⟩
  · have ha : 0 < aBar d Z ε σ t := div_pos (mul_pos hf hv) hr
    have hd : (-dampingRate B.b*root Z ε t)*aBar d Z ε σ t =
        -(dampingRate B.b*d.F)*vBar d Z ε σ t := by unfold aBar; field_simp
    have hy := mul_le_mul_of_nonneg_right hx ha.le
    rw [hd] at hy
    linarith only [hy,mul_lt_mul_of_pos_right d.damp hv]
  rw [neg_div,mul_neg,sub_neg_eq_add]
  positivity

structure IncomingRange (d : FactorsX B₀) (Z ε σ M : ℝ) : Prop where
  small : Narrow B₀ ε
  initial : 0 < σ
  large : thresholdAt h a B₀.C ≤ M
  square : (d.cost*σ/η ε)^2 ≤ σ
  drift : ε*(d.cost*σ/η ε) ≤ σ

lemma IncomingRange.range (g : IncomingRange d z₀.T ε σ M)
    (Q : Entry h.S h.J h.q₀ 0 ε x z₀ r) (ht : 0 ≤ t) (hr : M*η ε^2 ≤ z₀.T-ε*t) :
    RangeX d z₀.T ε σ t := by
  have he := Q.he.1
  have hm := (threshold_ge h a B₀.C).trans g.large
  exact ⟨he,g.initial,⟨(Real.sqrt_sq (eta_positive he).le).symm.le.trans (Real.sqrt_le_sqrt
    ((le_mul_of_one_le_left (sq_nonneg _) hm).trans hr)),
    Real.sqrt_le_one.mpr ((sub_le_self _ (mul_nonneg he.le ht)).trans Q.time)⟩,g.square,g.drift⟩

lemma IncomingRange.fence (g : IncomingRange d z₀.T ε σ M)
    (Q : Entry h.S h.J h.q₀ 0 ε x z₀ r) (P : Slab h a ε r q δ s T)
    (hr : M*η ε^2 ≤ z₀.T-ε*T) :
    Fence B₀ ε σ r s T (aBar d z₀.T ε σ) (vBar d z₀.T ε σ) := by
  have ht (t : ℝ) (ht : t ∈ Icc s T) :=
    hr.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 P.eps.le) _)
  have hb (t : ℝ) (hu : t ∈ Icc s T) := g.range Q (P.first _ hu).clock.1 (ht t hu)
  refine ⟨g.small,fun u hu t hv h₁ => (hb t hv).mono (hb u hu) h₁,
    fun t hu => (hb t hu).room,fun t hu => (hb t hu).slow,?_⟩
  intro t hu
  have hp := P.first _ hu
  have hl := (div_pos B₀.level.1 P.eps).trans_le ((div_le_iff₀' P.eps).mpr hp.late)
  exact (hb t hu).mean (damping B₀.rates Q B₀.level.1 g.large ⟨hl,hp.clock.2⟩ hp.late (ht t hu))

end FoldExit.Span
