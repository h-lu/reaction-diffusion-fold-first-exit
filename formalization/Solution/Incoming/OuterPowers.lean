module

public import Solution.Incoming.OuterSizes

@[expose] public section

/-! # Quantitative control of the source and of the initial transient -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {e a b t K U d : ℝ}

def forcingFactor (A : OperatorWindow ip) (U : ℝ) :=
  A.Fbound*U^2 + lowerBoundCoeff ip * 4 * ((ip.C_Ge+ip.L_G_e)*U)

def motionFactor (A : OperatorWindow ip) := 768*A.Rlip*A.V

def decayFactor (A : OperatorWindow ip) (U : ℝ) :=
  8 / energyRate p * (U+16*A.Rbound) +
    4 * (forcingFactor A U + motionFactor A) / energyRate p

lemma OuterScale.force (h : OuterScale e a) (A : OperatorWindow ip) (hU : 0 ≤ U) :
    forcingCost A (((4/a)⁻¹)^2) e (U*a^10) ≤ forcingFactor A U * a^17 := by
  have ha := h.pos
  have hF := A.hF
  have hB := (pole_coefficients ip).2.2
  have hG := ip.hC_Ge_pos
  have hG' := zero_le_one.trans ip.hL_G_e_ge
  have h₁ := mul_le_mul_of_nonneg_left (h.order (by decide : 17 ≤ 20))
    (show 0 ≤ A.Fbound*U^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (h.order (by decide : 17 ≤ 21))
    (show 0 ≤ lowerBoundCoeff ip*4*((ip.C_Ge+ip.L_G_e)*U) by positivity)
  rw [forcingCost,Real.sqrt_sq (by positivity),div_inv_eq_mul,h.parameter,forcingFactor,add_mul _ _ (a^17)]
  refine add_le_add (le_trans (le_of_eq ?_) h₁) (le_trans (le_of_eq ?_) h₂)
  · ring
  · field_simp

lemma OuterScale.motion (h : OuterScale e a) (A : OperatorWindow ip) :
    motionCost A (4/a) e (a^3/2/e) ≤ motionFactor A * a^17 := by
  have ha := h.pos
  have hR := A.Rlip_nonneg
  have hV := A.hV
  have h₁ := mul_le_mul_of_nonneg_left (h.order (by decide : 17 ≤ 20))
    (show 0 ≤ 256*A.Rlip*A.V by positivity)
  rw [motionCost,mul_div_cancel₀ _ h.eps.ne',h.parameter]
  calc
    _ = 256*A.Rlip*A.V*a^20 + 512*A.Rlip*A.V*a^17 := by field_simp; ring
    _ ≤ _ := by unfold motionFactor; linarith only [h₁]

lemma OuterScale.transient (h : OuterScale e a) (ht : a^3 ≤ t) {c : ℝ} (hc : 0 < c) :
    Real.exp (-(c*(4/a)⁻¹)*(t/e - a^3/2/e)) ≤ 8/c*a^6 := by
  have ha := h.pos
  have hs : c/8*(a^8)⁻¹ ≤ c*(4/a)⁻¹*(t/e - a^3/2/e) := by
    calc
      _ = c*(4/a)⁻¹*(a^3/e - a^3/2/e) := by rw [h.parameter]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sub_le_sub_right (div_le_div_of_nonneg_right ht h.eps.le) _)
        (by positivity)
  rw [neg_mul,Real.exp_neg]
  have h₁ := hs.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  exact (inv_anti₀ (by positivity) h₁).trans ((le_of_eq
    (show (c/8*(a^8)⁻¹)⁻¹ = 8/c*a^8 by field_simp)).trans
    (mul_le_mul_of_nonneg_left (h.order (by decide)) (by positivity)))

lemma OuterScale.decay (h : OuterScale e a) (A : OperatorWindow ip)
    (hU : 0 ≤ U) (ht : a^3 ≤ t) :
    outerCost A e (a^3/2/e) (t/e) (4/a) (U*a^10) ≤ decayFactor A U * a^16 := by
  have ha := h.pos
  have hc := energyRate_pos ip.rp.fc.fb.hL
  have hR := A.Rbound_nonneg
  have he := h.eps
  rw [outerCost,decayFactor,add_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_right (h.transient ht hc)
    (by positivity)).trans_eq ?_) ((div_le_div_of_nonneg_right
    (add_le_add (h.force A hU) (h.motion A)) (by positivity)).trans_eq ?_)
  · rw [h.parameter]
    field_simp
    ring
  · field_simp

end FoldExit.Incoming
