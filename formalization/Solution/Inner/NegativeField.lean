module

public import Solution.Inner.NegativeMean

public section

/-! # Integrating the slow error over a negative interval of length at most a⁻⁴ -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

lemma Comparison.left_size (h : Comparison q e a K t u δ) (hs : s ∈ Icc (-length a) t)
    (hs' : s ≤ -64) (hm : modest q a K s u δ) :
    |u s| ≤ 6*(a^2)⁻¹ := by
  have hw := (h.powers.left_data h.coeff ⟨hs.1,hs'⟩).1
  have hd := hm.one h.coeff.one (right_mem_Icc.mpr hs.1)
  linarith only [abs_sub_abs_le_abs_sub (u s) (q.W s),hd,h.powers.inv_order 2,hw]

lemma Comparison.left_field (h : Comparison q e a K t u δ) (l : LeftRange a K)
    (hs : s ∈ Icc (-length a) t) (hs' : s ≤ -64)
    (hm : modest q a K s u δ) : δ s ≤ leftField K*a^6 := by
  let N := K*(37+leftMean K)*a^10
  have ha := h.powers.pos
  have hk := h.coeff.pos
  have hN : 0 ≤ N := by have := leftMean_pos hk; unfold N; positivity
  have hl := l.log_ok h.powers h.coeff ⟨le_rfl,hs.1.trans hs'⟩
  have h₀ := h.field _ (left_mem_Icc.mpr h.start) _ hs hl (fun y => N*y)
    (by fun_prop) (by
      intro y hy
      have hy' : y ∈ Icc (-length a) t := ⟨hy.1.le,hy.2.le.trans hs.2⟩
      have hy₀ := hy.2.le.trans hs'
      have hm' : modest q a K y u δ := fun v hv => hm v ⟨hv.1,hv.2.trans hy.2.le⟩
      have hw := (h.powers.left_data h.coeff ⟨hy.1.le,hy₀⟩).1
      refine ⟨hw.trans (le_trans ?_ (l.confine h.powers)), N,
        ((hasDerivAt_id' y).const_mul N).congr_deriv (mul_one _),?_⟩
      · linarith only [h.powers.inv_order 2]
      have h₂ := (h.powers.mean_powers (h.left_size hy' hy₀ hm')).2.2.2
      unfold N
      rw [mul_assoc K]
      apply mul_le_mul_of_nonneg_left _ hk.le
      unfold fieldRemainder
      linarith only [h₂,h.coarse l hy' hy₀ hm',h.powers.order (by decide : 10 ≤ 13),
        h.powers.order (by decide : 10 ≤ 28)])
  have h₁ : N*s-N*(-length a) ≤ K*(37+leftMean K)*a^6 := by
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hs'] : s- -length a ≤ length a)
      hN).trans_eq (by unfold N length; field_simp)
  unfold leftField
  linarith only [h₀,h₁,h.matched,mul_le_mul_of_nonneg_left
    (h.powers.order (by decide : 6 ≤ 9)) hk.le]

end FoldExit.Inner
