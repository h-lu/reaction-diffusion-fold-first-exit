module

public import Solution.Outgoing.FlightRange
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

@[expose] public section

/-! # Inverse time on a closed observation half-line -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {a b C x t : ℝ} {f T o : ℝ → ℝ}

structure FlightInverse (T o : ℝ → ℝ) (a b : ℝ) : Prop where
  strict : StrictMonoOn T (Ioc a b)
  toSection : T b = 0
  domain : ∀ t ≤ 0, o t ∈ Ioc a b
  inverse : ∀ t ≤ 0, T (o t) = t

lemma FlightInverse.section (h : FlightInverse T o a b) : o 0 = b :=
  h.strict.injOn (h.domain 0 le_rfl)
    (right_mem_Ioc.mpr ((h.domain 0 le_rfl).1.trans_le (h.domain 0 le_rfl).2))
    ((h.inverse 0 le_rfl).trans h.toSection.symm)

lemma FlightInverse.lt (h : FlightInverse T o a b) (ht : t ≤ 0) (hx : x ∈ Ioc a b)
    (h₁ : t < T x) : o t < x := by
  by_contra! hy
  exact h₁.not_ge ((h.strict.monotoneOn hx (h.domain t ht) hy).trans_eq (h.inverse _ ht))

lemma FlightInverse.limit (h : FlightInverse T o a b) : Tendsto o atBot (𝓝 a) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [eventually_le_atBot (0:ℝ)] with y hy
    exact hx.trans (h.domain y hy).1
  intro x hx
  rcases le_or_gt x b with h₁|h₁
  · filter_upwards [eventually_le_atBot (0:ℝ),eventually_lt_atBot (T x)] with y hy hy'
    exact h.lt hy ⟨hx,h₁⟩ hy'
  filter_upwards [eventually_le_atBot (0:ℝ)] with y hy
  exact (h.domain y hy).2.trans_lt h₁

lemma FlightInverse.continuous (h : FlightInverse T o a b) :
    ContinuousOn o (Iic 0) := by
  intro t ht
  have hd := h.domain t ht
  apply tendsto_order.mpr
  constructor
  · intro x hx
    rcases le_or_gt x a with h₁|h₁
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact h₁.trans_lt (h.domain y hy).1
    have h₂ : x ∈ Ioc a b := ⟨h₁,hx.le.trans hd.2⟩
    have hl := (h.strict h₂ hd hx).trans_eq (h.inverse _ ht)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl)]
      with y hy hy'
    by_contra! h₃
    exact (show T x < y from hy').not_ge
      ((h.inverse _ hy).symm.trans_le (h.strict.monotoneOn (h.domain _ hy) h₂ h₃))
  intro x hx
  rcases le_or_gt x b with h₁|h₁
  · have h₂ : x ∈ Ioc a b := ⟨hd.1.trans hx,h₁⟩
    have hu := (h.inverse _ ht).symm.trans_lt (h.strict hd h₂ hx)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)]
      with y hy hy'
    exact h.lt hy h₂ hy'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (h.domain y hy).2.trans_lt h₁

lemma FlightInverse.deriv (h : FlightInverse T o a b) (ht : t ≤ 0)
    (hd : HasDerivAt T C⁻¹ (o t)) (hp : 0 < C) :
    HasDerivWithinAt o C (Iic 0) t := by
  have h₁ : Tendsto o (𝓝[Iic 0] t) (𝓝[univ] o t) := by
    rw [nhdsWithin_univ]
    exact h.continuous t ht
  have h₂ : T ∘ o =ᶠ[𝓝[Iic 0] t] id := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact h.inverse x hx
  have h₃ := (hd.hasFDerivAt_equiv (inv_ne_zero hp.ne')).hasFDerivWithinAt.of_local_left_inverse
    h₁ ht h₂
  have he : HasDerivWithinAt o (C⁻¹)⁻¹ (Iic 0) t := h₃
  rwa [inv_inv] at he

end FoldExit.Outgoing
