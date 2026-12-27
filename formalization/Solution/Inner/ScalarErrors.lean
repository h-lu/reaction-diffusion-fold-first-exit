module

public import Solution.Inner.ScalarDynamics

@[expose] public section

/-! # Comparison inequalities for an observed portion of the inner interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

def meanRemainder (q : ScalarData) (a s x δ y : ℝ) :=
  a^32*x^4 + a^28*x^2 + a^24 + a^22*|x| + δ +
    |x^3-q.W s^3| + |s| * |x-q.W s| + y

def fieldRemainder (q : ScalarData) (a s x : ℝ) :=
  a^13 + a^32*x^2 + |x-q.W s|

def confined (a : ℝ) (u : ℝ → ℝ) (s : ℝ) :=
  ∀ y ∈ Icc (-length a) s, |u y| ≤ (a^17)⁻¹

structure Comparison (q : ScalarData) (e a K t : ℝ) (u δ : ℝ → ℝ) : Prop where
  coeff : q.bounded K
  powers : Scale e a
  start : -length a ≤ t
  stop : t ≤ q.pole - a^16
  initial : |u (-length a) - q.W (-length a)| ≤ K*a^10
  matched : δ (-length a) ≤ K*a^6
  regular : ∀ s ∈ Icc (-length a) t, DifferentiableAt ℝ u s
  nonneg : ∀ s ∈ Icc (-length a) t, 0 ≤ δ s
  continuous : ContinuousOn δ (Icc (-length a) t)
  mean : ∀ s ∈ Icc (-length a) t, |q.logTerm e s| ≤ (a^10)⁻¹ → δ s ≤ 1 → ∀ y : ℝ,
    (y = 1 ∨ (y = a^15 ∧ -length a/2 ≤ s ∧ confined a u s)) →
    |q.discrepancy e u s| ≤ K*meanRemainder q a s (u s) (δ s) y
  field : ∀ l ∈ Icc (-length a) t, ∀ r ∈ Icc l t,
    |q.logTerm e l| ≤ (a^10)⁻¹ →
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc l r) →
    (∀ s ∈ Ioo l r, |q.W s| ≤ (a^17)⁻¹ ∧ ∃ v, HasDerivAt g v s ∧
      K*fieldRemainder q a s (u s) ≤ v) →
    δ r ≤ δ l + K*a^9 + (g r-g l)

lemma Comparison.before (h : Comparison q e a K t u δ) (hs : s ≤ t) : s < q.pole :=
  hs.trans_lt (h.stop.trans_lt (sub_lt_self _ (pow_pos h.powers.pos _)))

end FoldExit.Inner
