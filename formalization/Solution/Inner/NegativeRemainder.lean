module

public import Solution.Inner.NegativePowers

public section

/-! # A bound shared by the coarse and refined negative-time comparisons -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

lemma left_remainder (h : Scale e a) {x y v : ℝ} (hs : |s| ≤ (a^4)⁻¹)
    (hx : |x| ≤ 6*(a^2)⁻¹) (hw : |q.W s| ≤ 5*(a^2)⁻¹) :
    meanRemainder q a s x v y ≤ 1333*a^24+6*a^20+v+109*(a^4)⁻¹*|x-q.W s|+y := by
  have hp := h.pos
  obtain ⟨h₁,h₂,h₃,_⟩ := h.mean_powers hx
  have hw' : |q.W s| ≤ 6*(a^2)⁻¹ := by
    linarith only [hw,h.inv_order 2]
  have h₄ := cube_change hx hw'
  rw [show 3*(6*(a^2)⁻¹)^2=108*(a^4)⁻¹ by field_simp; ring] at h₄
  unfold meanRemainder
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right hs (abs_nonneg (x-q.W s))]

lemma coarse_remainder (h : Scale e a) {x v : ℝ} (hs : |s| ≤ (a^4)⁻¹)
    (hd : |x-q.W s| ≤ 1) (hv : v ≤ 1) (hw : |q.W s| ≤ 5*(a^2)⁻¹) :
    meanRemainder q a s x v 1 ≤ 2000*(a^8)⁻¹ := by
  have hx : |x| ≤ 6*(a^2)⁻¹ := by
    linarith only [abs_sub_abs_le_abs_sub x (q.W s),hd,h.inv_order 2,hw]
  refine (left_remainder h hs hx hw).trans ?_
  linarith only [pow_le_one₀ h.pos.le h.unit (n := 24),pow_le_one₀ h.pos.le h.unit (n := 20),
    hv,h.inv_order 8,h.inv_le (by decide : 4 ≤ 8),
    mul_le_mul_of_nonneg_left hd (zero_le_one.trans (h.inv_order 4))]

end FoldExit.Inner
