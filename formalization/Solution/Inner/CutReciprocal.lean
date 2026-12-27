module

public import Solution.Inner.CutLinear

public section

/-! # Quadratic error in reciprocal time and the endpoint logarithm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}
variable {x y z v P D N A T : ℝ}
variable {u δ : ℝ → ℝ}

lemma CutEstimate.quadratic (h : CutEstimate q e a K C L s u) :
    |(s-q.pole)/η e+1/(q.k*(η e*u s))+cutLinear q.k a (u s)| ≤
      2*ratioCost K C L^2*a^6 := by
  let R := q.k*a^16*u s
  have ha := h.powers.pos
  have hf : 1/2 ≤ R := (ratio_half h.ratio h.small).1
  have hp : 0 < R := (by norm_num : (0:ℝ) < 1/2).trans_le hf
  have he : (s-q.pole)/η e+1/(q.k*(η e*u s))+cutLinear q.k a (u s) =
      (R-1)^2/(a^16*R) := by
    rw [show s-q.pole= -(a^16) by linarith only [h.atCut],h.powers.eta,
      show q.k*(a^32*u s) = a^16*R by unfold R; ring]
    change -a^16/a^32+1/(a^16*R)+(R-1)/a^16 = _
    field_simp
    ring
  rw [he,abs_of_nonneg (by positivity : 0 ≤ (R-1)^2/(a^16*R)),div_le_iff₀ (by positivity)]
  have hu : |R-1| ≤ ratioCost K C L*a^15 := h.ratio
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left (h.powers.order (by decide : 22 ≤ 30))
    (sq_nonneg (ratioCost K C L)),mul_le_mul_of_nonneg_left hf
    (show 0 ≤ ratioCost K C L^2*a^22 by positivity)]

lemma CutEstimate.logarithm (h : CutEstimate q e a K C L s u) :
    |Real.log (η e*u s)+ell e+Real.log (q.k*(q.pole-s))| ≤ 2*ratioCost K C L*a^6 := by
  have ha := h.powers.pos
  have hk := h.coeff.kpos
  have hp := h.coeff.pos
  have hb : 0 < η e*u s := lt_of_lt_of_le (by positivity) h.gap.1
  have he := eta_positive h.powers.eps
  have hl := ratio_log h.ratio h.small
  have hr : 0 ≤ ratioCost K C L :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.ratio) (pow_pos ha 15)
  rw [ell,h.atCut,Real.log_mul hb.ne' (one_div_pos.mpr he).ne' |>.symm,
    ← Real.log_mul (mul_pos hb (one_div_pos.mpr he)).ne' (mul_pos hk (pow_pos ha 16)).ne',
    show η e*u s*(1/η e)*(q.k*a^16)=q.k*a^16*u s by field_simp]
  rw [← mul_assoc] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (h.powers.order (by decide : 6 ≤ 15)) (by positivity))

end FoldExit.Inner
