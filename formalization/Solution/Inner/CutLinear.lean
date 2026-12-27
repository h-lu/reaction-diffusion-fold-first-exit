module

public import Solution.Inner.CutEstimate

@[expose] public section

/-! # The linear part of reciprocal time at the moving endpoint -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}
variable {x y z v P D N A T : ℝ}
variable {u δ : ℝ → ℝ}

def cutLinear (k a x : ℝ) := (k*a^16*x-1)/a^16

lemma CutEstimate.split (h : CutEstimate q e a K C L s u) :
    cutLinear q.k a (u s) - (q.k*(q.pole-s)^2*q.Z s-ell e*q.shift) =
      (q.k*(q.pole-s)*q.W s-1)/(q.pole-s)+q.k*((q.pole-s)^2*q.defect e u s) -
        ell e*q.shift*(q.k*(q.pole-s)^2*deriv q.W s-1) := by
  have ha := h.powers.pos
  rw [ScalarData.defect,h.atCut,h.powers.eta]
  unfold cutLinear ScalarData.first correction
  change (q.k*a^16*u s-1)/a^16 - (q.k*(a^16)^2*q.Z s-ell e*q.shift) =
    (q.k*a^16*q.W s-1)/a^16+
      q.k*((a^16)^2*((u s-q.W s)/a^32-(q.Z s-ell e*q.shift*deriv q.W s))) -
        ell e*q.shift*(q.k*(a^16)^2*deriv q.W s-1)
  field_simp
  ring

def linearCost (K C L : ℝ) := L+K*cutDefectCost K C+32*(6*K)*L

lemma CutEstimate.linear (h : CutEstimate q e a K C L s u) :
    |cutLinear q.k a (u s) - (q.k*(q.pole-s)^2*q.Z s-ell e*q.shift)| ≤ linearCost K C L*a^6 := by
  have ha := h.powers.pos
  have hl := h.jet.pos
  have hk := h.coeff.pos
  have hr := h.jet.gap
  have h₁ : |(q.k*(q.pole-s)*q.W s-1)/(q.pole-s)| ≤ L*a^6 := by
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
    refine h.jet.mean.trans ?_
    rw [h.atCut]
    linarith only [mul_le_mul_of_nonneg_left (h.powers.order (by decide : 22 ≤ 32)) hl.le]
  have h₂ : |q.k*((q.pole-s)^2*q.defect e u s)| ≤ K*(cutDefectCost K C*a^6) := by
    rw [abs_mul,abs_of_pos h.coeff.kpos,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul h.coeff.fold.2 h.error (by positivity) hk.le
  have h₃ : |ell e*q.shift*(q.k*(q.pole-s)^2*deriv q.W s-1)| ≤ 32*(6*K)*L*a^6 := by
    rw [abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul h.powers.log (shift_bound h.coeff) (abs_nonneg _)
      (by positivity)) h.jet.slope (abs_nonneg _) (by positivity)).trans ?_
    rw [h.atCut,show 32*a⁻¹*(6*K)*(L*(a^16)^2)=32*(6*K)*L*a^31 by field_simp]
    exact mul_le_mul_of_nonneg_left (h.powers.order (by decide)) (by positivity)
  rw [h.split]
  exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by unfold linearCost; ring))

end FoldExit.Inner
