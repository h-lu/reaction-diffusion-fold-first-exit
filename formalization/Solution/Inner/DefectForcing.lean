module

public import Solution.Inner.LeftCorrection

@[expose] public section

/-! # The first correction is forced at the required order after initial damping -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

def leftError (K : ℝ) := 1340+leftField K+109*dampedMean K
def defectCost (K : ℝ) := K*(dampedMean K)^2+K*leftError K

lemma defectCost_pos (hk : 0 < K) : 0 < defectCost K := by
  have := dampedMean_pos hk
  have := leftField_pos hk
  unfold defectCost leftError
  positivity

lemma Comparison.precise (h : Comparison q e a K t u δ) (l : LeftRange a K)
    (hs : s ∈ Icc (-length a/2) t) (hs' : s ≤ -64) :
    |q.discrepancy e u s| ≤ K*leftError K*a^6 := by
  have hp := h.powers
  have ha := hp.pos
  have hk := h.coeff.pos
  have hi : s ∈ Icc (-length a) t := ⟨by linarith only [l.long,hs.1],hs.2⟩
  have hm := h.control l hi hs'
  have hx : s ∈ Icc (-length a) (-64) := ⟨hi.1,hs'⟩
  have H := h.mean s hi (l.log_ok hp h.coeff hx) (hm s (right_mem_Icc.mpr hi.1)).2
    (a^15) (Or.inr ⟨rfl,hs.1,h.confined_left l hi hs'⟩)
  obtain ⟨hw,hs₀,_⟩ := hp.left_data h.coeff hx
  rw [mul_assoc K]
  refine H.trans (mul_le_mul_of_nonneg_left ((left_remainder hp hs₀
    (h.left_size hi hs' hm) hw).trans ?_) hk.le)
  have hd := mul_le_mul_of_nonneg_left (h.damped l hs hs')
    (show 0 ≤ 109*(a^4)⁻¹ by positivity)
  rw [show 109*(a^4)⁻¹*(dampedMean K*a^22) = 109*dampedMean K*a^18 by field_simp] at hd
  unfold leftError
  linarith only [hd,h.left_field l hi hs' hm,
    hp.order (by decide : 6 ≤ 24),hp.order (by decide : 6 ≤ 20),hp.order (by decide : 6 ≤ 15),
    mul_le_mul_of_nonneg_left (hp.order (by decide : 6 ≤ 18)) (dampedMean_pos hk).le]

lemma Comparison.precise_force (h : Comparison q e a K t u δ) (l : LeftRange a K)
    (hs : s ∈ Icc (-length a/2) t) (hs' : s ≤ -64) :
    |q.k*(u s-q.W s)^2/η e+q.discrepancy e u s| ≤ defectCost K*a^6 := by
  have ha := h.powers.pos
  have hk := h.coeff.pos
  have hd := pow_le_pow_left₀ (abs_nonneg _) (h.damped l hs hs') 2
  rw [sq_abs] at hd
  rw [defectCost,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h.precise l hs hs'))
  rw [abs_div,abs_mul,abs_of_pos h.coeff.kpos,abs_of_nonneg (sq_nonneg _),
    abs_of_pos (eta_positive h.powers.eps),h.powers.eta]
  refine (div_le_div_of_nonneg_right (mul_le_mul h.coeff.fold.2 hd (sq_nonneg _) hk.le)
    (pow_nonneg ha.le 32)).trans ?_
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left
    (h.powers.order (by decide : 6 ≤ 12)) (show 0 ≤ K*(dampedMean K)^2 by positivity))

end FoldExit.Inner
