module

public import Solution.Incoming.LagSource

public section

/-! # Cancellation of the pole in the actual displacement source -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {e d : ℝ}

private lemma combine_pole {F G S Z P : X} {ξ : ℝ} (he : 0 < e) (k d : ℝ) :
    e⁻¹ • (F-S) + d⁻¹ • k⁻¹ • P =
    e⁻¹ • ((F-G-ξ • Z) + (ξ+e/(k*d)) • Z + (e/(k*d)) • (P-Z) + (G-S)) := by
  rw [add_smul,smul_sub _ P Z,show F-G-ξ • Z + (ξ • Z+(e/(k*d)) • Z) +
      ((e/(k*d)) • P-(e/(k*d)) • Z)+(G-S) = F-S+(e/(k*d)) • P by abel,
    smul_add,smul_smul,smul_smul]
  congr 2
  rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ he.ne',one_mul,mul_inv_rev]

private lemma lag_coefficient {A K U V L : ℝ} (he : 0 < e) (hd : d ∈ Ioc (0:ℝ) 1)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    e⁻¹ * (A*(e + e^2/d^(5/2:ℝ)) + K*(e/Real.sqrt d + e^2/d^(5/2:ℝ))*U +
      e/d*(V*Real.sqrt d) + L*e*logWeight d/Real.sqrt d) ≤
      (A+K*U+V+L)*logWeight d/Real.sqrt d + ((A+K*U)*e)*d^(-(5/2:ℝ)) := by
  have h := hd.1
  have hs := Real.sqrt_pos.mpr h
  have hq := logWeight_one d
  have ha : e/d*(V*Real.sqrt d) = e*V/Real.sqrt d := by
    field_simp
    rw [Real.sq_sqrt h.le,mul_comm]
  have h₀ : Real.sqrt d ≤ logWeight d := (Real.sqrt_le_one.mpr hd.2).trans hq
  rw [ha,Real.rpow_neg h.le]
  calc
    _ = (A*Real.sqrt d+K*U+V+L*logWeight d)/Real.sqrt d + ((A+K*U)*e)*(d^(5/2:ℝ))⁻¹ := by
      have : 0 < d^(5/2:ℝ) := by positivity
      field_simp
      ring
    _ ≤ _ := by
      refine add_le_add (div_le_div_of_nonneg_right ?_ hs.le) le_rfl
      linarith only [mul_le_mul_of_nonneg_left h₀ hA,
        le_mul_of_one_le_right (mul_nonneg hK hU) hq,le_mul_of_one_le_right hV hq]

lemma lag_cancellation {F G S Z P : X} {ξ k A K U V L : ℝ}
    (he : 0 < e) (hd : d ∈ Ioc (0:ℝ) 1) (hk : 1 ≤ k)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hF : ‖F-G-ξ • Z‖ ≤ A*(e + e^2/d^(5/2:ℝ)))
    (hξ : |ξ + e/(k*d)| ≤ K*(e/Real.sqrt d + e^2/d^(5/2:ℝ)))
    (hZ : ‖Z‖ ≤ U) (hP : ‖Z-P‖ ≤ V*Real.sqrt d)
    (hG : ‖G-S‖ ≤ L*e*logWeight d/Real.sqrt d) :
    ‖e⁻¹ • (F-S) + d⁻¹ • k⁻¹ • P‖ ≤ (A+K*U+V+L)*logWeight d/Real.sqrt d +
      ((A+K*U)*e)*d^(-(5/2:ℝ)) := by
  have hd' := hd.1
  have hk' := one_pos.trans_le hk
  have hb : ‖(ξ+e/(k*d)) • Z‖ ≤ K*(e/Real.sqrt d + e^2/d^(5/2:ℝ))*U := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hξ hZ (norm_nonneg _) (by positivity)
  have hc : ‖(e/(k*d)) • (P-Z)‖ ≤ e/d*(V*Real.sqrt d) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),norm_sub_rev]
    exact mul_le_mul (div_le_div_of_nonneg_left he.le hd' (le_mul_of_one_le_left hd'.le hk))
      hP (norm_nonneg _) (by positivity)
  rw [combine_pole (ξ := ξ) (G := G) (Z := Z) he,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr he)]
  refine le_trans ?_ (lag_coefficient (L := L) he hd hA hK hU hV)
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hF hb)) hc))
    hG)) (inv_pos.mpr he).le

end FoldExit.Incoming
