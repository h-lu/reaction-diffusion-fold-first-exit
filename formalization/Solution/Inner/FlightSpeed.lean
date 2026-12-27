module

public import Solution.Inner.ExitField
public import Solution.Outgoing.InfinitePast
public import Solution.Outgoing.SectionFlow

public section

/-! # Uniform upper speed and inverse estimates for the frozen motion -/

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
variable {o : ℝ → ℝ} {Q : ℝ}

lemma FrozenEstimates.upper (h : FrozenEstimates f G₀ k c ψ d N P Q)
    (hd : d ≤ 1) (hb : b ∈ Ioc (0:ℝ) d) : f b ≤ 3*N*b^2 := by
  have hn := h.kpos.trans_le h.fold.2
  have hx := pow_le_pow_of_le_one hb.1.le (hb.2.trans hd) (show 2 ≤ (3:ℕ) by decide)
  linarith only [(abs_le.mp (h.velocity b hb)).2,
    mul_le_mul_of_nonneg_right h.fold.2 (sq_nonneg b),mul_le_mul_of_nonneg_left hx hn.le]

lemma FrozenEstimates.inverse (h : FrozenEstimates f G₀ k c ψ d N P Q)
    (hd : d ≤ 1) (ha : a ∈ Ioc (0:ℝ) d) (hb : b ∈ Ioc (0:ℝ) d) :
    |a-b| ≤ 3*N*|timeMap f k c a-timeMap f k c b| := by
  let g := fun x => 3*N*timeMap f k c x
  have hn := h.kpos.trans_le h.fold.2
  have hf : ∀ x ∈ Ioc (0:ℝ) d, HasDerivAt g (3*N*(f x)⁻¹) x :=
    fun x hx => (timeMap_deriv h.time h.kpos hx).const_mul _
  have hg {x y : ℝ} (hx : x ∈ Ioc 0 d) (hy : y ∈ Ioc 0 d) (he : x ≤ y) :
      y-x ≤ 3*N*|timeMap f k c y-timeMap f k c x| := by
    have hs : Icc x y ⊆ Ioc 0 d := fun _ h₀ => ⟨hx.1.trans_le h₀.1,h₀.2.trans hy.2⟩
    have hc : ContinuousOn g (Icc x y) :=
      fun t ht => (hf t (hs ht)).continuousAt.continuousWithinAt
    have hj := scalar_majorant (c := fun x => x) he continuousOn_id hc (by
      intro t ht
      have ht' := hs (Ioo_subset_Icc_self ht)
      refine ⟨_,_,hasDerivAt_id' t,hf t ht',?_⟩
      rw [← div_eq_mul_inv,one_le_div (h.pos ht')]
      exact (h.upper hd ht').trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ ht'.1.le (ht'.2.trans hd))))
    unfold g at hj
    rw [← mul_sub] at hj
    exact hj.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  rcases le_total b a with ht|ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    exact hg hb ha ht
  rw [abs_sub_comm,abs_sub_comm (timeMap _ _ _ a),abs_of_nonneg (sub_nonneg.mpr ht)]
  exact hg ha hb ht

end FoldExit.Inner
