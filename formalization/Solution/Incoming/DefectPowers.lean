module

public import Solution.Incoming.OuterPowers

@[expose] public section

/-! # Scaling the outer defect in the slow equation -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {e a b t K U d : ℝ}

lemma decayFactor_nonneg (A : OperatorWindow ip) (hU : 0 ≤ U) : 0 ≤ decayFactor A U := by
  have := energyRate_pos ip.rp.fc.fb.hL
  have := A.Rbound_nonneg
  have := A.hF
  have := (pole_coefficients ip).2.2
  have := ip.hC_Ge_pos
  have := zero_le_one.trans ip.hL_G_e_ge
  have := A.Rlip_nonneg
  have := A.hV
  unfold decayFactor forcingFactor motionFactor
  positivity

def defectFactor (A : OperatorWindow ip) (U : ℝ) :=
  A.Gbound*U^2 + ip.M_d1g * decayFactor A U + A.remainder*64*U^2 + A.Klip*256*U

lemma defectFactor_nonneg (A : OperatorWindow ip) (hU : 0 ≤ U) : 0 ≤ defectFactor A U := by
  have := A.hG
  have := ip.hM_d1g_nn
  have := A.remainder_nonneg
  have := A.Klip_nonneg
  have := decayFactor_nonneg A hU
  unfold defectFactor
  positivity

lemma OuterScale.defect (h : OuterScale e a) (A : OperatorWindow ip) (hU : 0 ≤ U) :
    defectCost A e (4/a) (U*a^10) (decayFactor A U * a^16) ≤ defectFactor A U * a^3 := by
  have ha := h.pos
  have := A.hG
  have := ip.hM_d1g_nn
  have := A.remainder_nonneg
  have := A.Klip_nonneg
  have := decayFactor_nonneg A hU
  rw [defectCost,h.parameter]
  calc
    _ = A.Gbound*U^2*a^8 + ip.M_d1g*decayFactor A U*a^4 + A.remainder*64*U^2*a^5 +
      A.Klip*256*U*a^6 := by field_simp; ring
    _ ≤ _ := by
      unfold defectFactor
      rw [add_mul,add_mul _ _ (a^3),add_mul _ _ (a^3)]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (h.order (by decide)) (by positivity))
        (mul_le_mul_of_nonneg_left (h.order (by decide)) (by positivity)))
        (mul_le_mul_of_nonneg_left (h.order (by decide)) (by positivity)))
        (mul_le_mul_of_nonneg_left (h.order (by decide)) (by positivity))

end FoldExit.Incoming
