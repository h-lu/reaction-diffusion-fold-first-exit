module

public import Solution.Inner.FrozenMean

@[expose] public section

/-! # Bound on elapsed time when the velocity dominates the square -/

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

structure Growth (f : ℝ → ℝ) (b s t : ℝ) : Prop where
  start : s ≤ t
  pos : 0 < b
  initial : b < f s
  regular : ∀ y ∈ Icc s t, DifferentiableAt ℝ f y
  lower : ∀ y ∈ Icc s t, b ≤ f y → f y^2/16 ≤ deriv f y

variable {f : ℝ → ℝ}

lemma Growth.above (h : Growth f b s t) {y : ℝ} (hy : y ∈ Icc s t) : b < f y := by
  have hf : ContinuousOn f (Icc s t) :=
    fun x hx => (h.regular x hx).continuousAt.continuousWithinAt
  by_contra! hbad
  obtain ⟨v,hv,he,hu⟩ := first_level hy.1 ((hf.neg).mono (Icc_subset_Icc_right hy.2))
    (neg_lt_neg h.initial) (neg_le_neg hbad)
  change -f v = -b at he
  have hl : (fun _ : ℝ => (0:ℝ)) v - 0 ≤ f v-f s := by
    refine scalar_majorant hv.1.le continuousOn_const
      (hf.mono (Icc_subset_Icc_right (hv.2.trans hy.2))) ?_
    intro u hu'
    have hz : u ∈ Icc s t := ⟨hu'.1.le,hu'.2.le.trans (hv.2.trans hy.2)⟩
    have ha : b < f u := neg_lt_neg_iff.mp (hu _ ⟨hu'.1.le,hu'.2⟩)
    exact ⟨_,_,hasDerivAt_const u (0:ℝ),(h.regular _ hz).hasDerivAt,
      (by positivity : 0 ≤ f u^2/16).trans (h.lower _ hz ha.le)⟩
  linarith only [he,hl,h.initial]

lemma Growth.reciprocal (h : Growth f b s t) {y : ℝ} (hy : y ∈ Icc s t) :
    HasDerivAt (fun u => -(f u)⁻¹) (deriv f y/f y^2) y ∧
    1/16 ≤ deriv f y/f y^2 := by
  have hp := h.pos.trans (h.above hy)
  refine ⟨(((h.regular y hy).hasDerivAt.inv hp.ne').neg).congr_deriv (by ring),?_⟩
  exact (le_div_iff₀ (sq_pos_of_pos hp)).mpr ((le_of_eq (by ring)).trans (h.lower _ hy (h.above hy).le))

lemma Growth.elapsed (h : Growth f b s t) : t-s ≤ 16/f s := by
  have hd : ∀ y, HasDerivAt (fun u : ℝ => u/16) (1/16) y :=
    fun y => (hasDerivAt_id' y).div_const 16
  have hf : ContinuousOn (fun u => -(f u)⁻¹) (Icc s t) :=
    fun _ hy => (h.reciprocal hy).1.continuousAt.continuousWithinAt
  have hm := scalar_majorant h.start (show ContinuousOn (fun u : ℝ => u/16) (Icc s t)
    from fun _ _ => (hd _).continuousAt.continuousWithinAt) hf fun u hu =>
    ⟨_,_,hd u,(h.reciprocal (Ioo_subset_Icc_self hu)).1,(h.reciprocal (Ioo_subset_Icc_self hu)).2⟩
  have hp := h.pos.trans (h.above (right_mem_Icc.mpr h.start))
  rw [div_eq_mul_inv]
  linarith only [hm,inv_pos.mpr hp]

end FoldExit.Inner
