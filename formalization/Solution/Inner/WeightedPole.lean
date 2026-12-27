module

public import Solution.Inner.PoleSource

@[expose] public section

/-! # Derivative of the Airy primitive and a logarithmic majorant -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}

def polePrimitive (q : ScalarData) (s : ℝ) := q.Y s^2*q.Z s

lemma primitive_deriv (u : q.bounded K) (hs : s < q.pole) :
    HasDerivAt (polePrimitive q)
      (q.Y s^2*rFun q.k q.ν q.c q.m q.d q.b q.χ s) s := by
  have h₁ : HasDerivAt (fun x => q.Y x^2) (-2*q.k*q.W s*q.Y s^2) s :=
    band_y_deriv u.kpos u.npos hs
  have h₂ : HasDerivAt q.Z (2*q.k*q.W s*q.Z s+
      rFun q.k q.ν q.c q.m q.d q.b q.χ s) s := hasDerivAt_zFun u.kpos u.npos hs
  exact (h₁.mul h₂).congr_deriv (by ring)

lemma PoleControl.integrand (h : PoleControl q C) (u : q.bounded K)
    (hs : s ∈ Ico (-64) q.pole) :
    |q.Y s^2*rFun q.k q.ν q.c q.m q.d q.b q.χ s| ≤ C^2*poleForce K C/(q.pole-s) := by
  have hp := sub_pos.mpr hs.2
  have hy := yFun_pos u.kpos u.npos hs.2
  have h₀ := pow_le_pow_left₀ hy.le (h.values s hs).2.1 2
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ (abs_nonneg _))
    hp.le).trans (le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (h.force u hs) (sq_nonneg _)))

lemma log_majorant {D B : ℝ} (ht : t < D) :
    HasDerivAt (fun x => -B*Real.log (D-x)) (B/(D-t)) t := by
  refine ((((hasDerivAt_id' t).const_sub D).log
    (sub_pos.mpr ht).ne').const_mul (-B)).congr_deriv ?_
  ring

lemma PoleControl.delta (h : PoleControl q C) (u : q.bounded K)
    (hs : s ∈ Ico (-64) q.pole) :
    |polePrimitive q s-polePrimitive q (-64)| ≤ C^2*poleForce K C *
      (Real.log (q.pole+64)-Real.log (q.pole-s)) := by
  let B := C^2*poleForce K C
  have hf : ContinuousOn (polePrimitive q) (Icc (-64) s) := fun x hx =>
    (primitive_deriv u (hx.2.trans_lt hs.2)).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun x => -B*Real.log (q.pole-x)) (Icc (-64) s) := fun x hx =>
    (log_majorant (hx.2.trans_lt hs.2)).continuousAt.continuousWithinAt
  exact (abs_majorant hs.1 hf hg (fun y hy => ⟨_,_,primitive_deriv u (hy.2.trans hs.2),
    log_majorant (hy.2.trans hs.2),h.integrand u ⟨hy.1.le,hy.2.trans hs.2⟩⟩)).trans_eq
      (by unfold B; rw [sub_neg_eq_add]; ring)

end FoldExit.Inner
