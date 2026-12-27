module

public import Solution.Inner.DefectForcing

@[expose] public section

/-! # Simultaneous control of the two defects at the fixed Airy time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

def fixedCost (K : ℝ) := 16^4*(dampedMean K+leftFirst K)+defectCost K

lemma fixedCost_pos (hk : 0 < K) : 0 < fixedCost K := by
  have := dampedMean_pos hk
  have := leftCost_pos hk
  have := defectCost_pos hk
  unfold fixedCost leftFirst
  positivity

lemma Comparison.fixed (h : Comparison q e a K t u δ) (l : LeftRange a K) {b : ℝ}
    (hb : b ∈ Icc (-length a/4) (-64)) (ht : b ≤ t) :
    |q.defect e u b| ≤ fixedCost K*a^6 ∧ δ b ≤ leftField K*a^6 ∧
      confined a u b := by
  have ha := h.powers.pos
  have hk := h.coeff.pos
  have hi : -length a/2 ≤ b := by linarith only [l.long,hb.1]
  have hi' : b ∈ Icc (-length a) t := ⟨by linarith only [l.long,hb.1],ht⟩
  refine ⟨?_,h.left_field l hi' hb.2 (h.control l hi' hb.2),h.confined_left l hi' hb.2⟩
  have hd : ∀ s ∈ Icc (-length a/2) b,
      HasDerivAt (q.defect e u) (2*q.k*q.W s*q.defect e u s +
        (q.k*(u s-q.W s)^2/η e+q.discrepancy e u s)) s :=
    fun s hs => defect_deriv h.coeff (h.before (hs.2.trans ht)) h.powers.eps
      (h.regular s ⟨by linarith only [hs.1,l.long],hs.2.trans ht⟩)
  have hh := scalar_decay hi (mul_nonneg (defectCost_pos hk).le (pow_nonneg ha.le 6))
    (u := q.defect e u) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => ⟨_,_,hd s (Ioc_subset_Icc_self hs),(h.coeff.damping (hs.2.trans hb.2)).trans
      (by norm_num),h.precise_force l ⟨hs.1.le,hs.2.trans ht⟩ (hs.2.trans hb.2)⟩)
  have he := h.powers.exp_decay (s := -length a/2) (t := b) (by linarith only [l.long,hb.1])
  rw [fixedCost,add_mul]
  refine hh.trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul he (h.defect_initial l ⟨le_rfl,hi.trans ht⟩ (hi.trans hb.2)) (abs_nonneg _)
    (by positivity)).trans_eq (by field_simp)

end FoldExit.Inner
