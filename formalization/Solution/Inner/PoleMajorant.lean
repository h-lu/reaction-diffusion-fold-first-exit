module

public import Solution.Inner.Truncated

@[expose] public section

/-! # Common integral majorant for both errors up to the truncated pole -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {r x y v D F R B : ℝ}

def majorant (q : ScalarData) (a B F s : ℝ) :=
  B*a^6*s+F*a^30/(q.pole-s)

lemma majorant_deriv (q : ScalarData) (a B F s : ℝ) (hs : s < q.pole) :
    HasDerivAt (majorant q a B F)
      (B*a^6+F*a^30/(q.pole-s)^2) s := by
  have hd := (hasDerivAt_const s (F*a^30)).div ((hasDerivAt_id' s).const_sub q.pole)
    (sub_pos.mpr hs).ne'
  exact (((hasDerivAt_id' s).const_mul (B*a^6)).add hd).congr_deriv (by ring)

lemma majorant_le (p : Scale e a) (h : q.bounded K) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hs : s ≤ q.pole-a^16) :
    majorant q a B F s-majorant q a B F (-64) ≤ (B*radius+F)*a^6 := by
  have ha := p.pos
  have hr : a^16 ≤ q.pole-s := by linarith only [hs]
  have hb : s+64 ≤ radius := by linarith only [pole_radius h,hs,pow_pos ha 16]
  have hi := div_le_div_of_nonneg_left (show 0 ≤ F*a^30 by positivity) (pow_pos ha 16) hr
  rw [show F*a^30/a^16=F*a^14 by field_simp] at hi
  have hp : 0 ≤ q.pole - -64 := by have := h.delay; change 0 < q.pole at this; linarith
  unfold majorant
  linarith only [hi,mul_le_mul_of_nonneg_left (p.order (by decide : 6 ≤ 14)) hF,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ B*a^6 by positivity),
    div_nonneg (show 0 ≤ F*a^30 by positivity) hp]

lemma Truncated.small (h : Truncated q a s x D) (p : Scale e a) (hd : D*a ≤ 1) :
    |x| ≤ (a^17)⁻¹ ∧ |q.W s| ≤ (a^17)⁻¹ := by
  have ha := p.pos
  have hu (y : ℝ) (hy : (q.pole-s)*|y| ≤ D) : |y| ≤ (a^17)⁻¹ := by
    rw [← one_div,le_div_iff₀ (pow_pos ha 17)]
    have hv := (mul_le_mul_of_nonneg_right h.dist.1 (abs_nonneg y)).trans hy
    linarith only [mul_le_mul_of_nonneg_right hv ha.le,hd]
  exact ⟨hu _ h.mean,hu _ h.airy⟩

end FoldExit.Inner
