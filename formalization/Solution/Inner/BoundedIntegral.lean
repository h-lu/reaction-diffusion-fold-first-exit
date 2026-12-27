module

public import Solution.Inner.PhysicalFamily
public import Solution.Outgoing.ExitCoefficients

@[expose] public section

/-! # A bounded density continuous locally off zero and its primitive -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp
variable {R σ L U P : ℝ} {ψ : X}
variable {T : ℝ}
variable {N : ℝ} {q : ScalarData} {g : Chart}
open MeasureTheory FoldExit.Outgoing
variable {k c l : ℝ} {f : ℝ → ℝ} {G₀ : ℝ → X}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → E}

structure BoundedDensity (φ : ℝ → E) (d C : ℝ) : Prop where
  regular : ∀ x ∈ Ioc (0:ℝ) d, ∀ᶠ y in 𝓝 x, ContinuousAt φ y
  bound : ∀ x ∈ Ioc (0:ℝ) d, ‖φ x‖ ≤ C

def accumulated (φ : ℝ → E) (x : ℝ) := ∫ y in (0:ℝ)..x, φ y

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma BoundedDensity.integral (h : BoundedDensity φ d C) (hb : b ∈ Icc (0:ℝ) d) :
    IntervalIntegrable φ volume 0 b := by
  have hs : Ioc 0 b ⊆ Ioc (0:ℝ) d := Ioc_subset_Ioc_right hb.2
  exact bounded_integral hb.1 (fun y hy =>
    (h.regular _ (hs hy)).self_of_nhds.continuousWithinAt) (fun y hy => h.bound _ (hs hy))

omit [CompleteSpace E] in
lemma BoundedDensity.size (h : BoundedDensity φ d C) (hb : b ∈ Icc (0:ℝ) d) :
    ‖accumulated φ b‖ ≤ C*b := by
  have hf : ∀ x ∈ uIoc 0 b, ‖φ x‖ ≤ C := by
    rw [uIoc_of_le hb.1]
    exact fun x hx => h.bound x ⟨hx.1,hx.2.trans hb.2⟩
  simpa only [sub_zero,abs_of_nonneg hb.1,accumulated] using
    intervalIntegral.norm_integral_le_of_norm_le_const hf

lemma BoundedDensity.deriv (h : BoundedDensity φ d C) (hb : b ∈ Ioc (0:ℝ) d) :
    HasDerivAt (accumulated φ) (φ b) b := by
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp (h.regular b hb)
  have hc : ContinuousOn φ W := fun _ hy => (hW hy).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (h.integral (Ioc_subset_Icc_self hb))
    (hc.stronglyMeasurableAtFilter ho b hw) (hW hw)
end

end FoldExit.Inner
