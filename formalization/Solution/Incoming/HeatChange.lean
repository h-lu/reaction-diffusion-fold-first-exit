module

public import Solution.Incoming.FirstGrowth

public section

/-! # Heat operator differences using the larger time in the denominator -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {n : ℕ} {s t u T L M B R d : ℝ} {a q : X} {P f : ℝ → X}

private lemma exp_change {μ : ℝ} (hμ : 0 ≤ μ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    |Real.exp (-μ*t)-Real.exp (-μ*s)| ≤ (t-s)/t := by
  have hd := sub_nonneg.mpr hst
  have hlt := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr hμ))
  rw [abs_of_nonpos (sub_nonpos.mpr hlt),neg_sub,le_div_iff₀ ht]
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (μ*s)) (Real.exp_pos (-μ*s)).le
  rw [← Real.exp_add,show -μ*s+μ*s = 0 by ring,Real.exp_zero] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-μ*(t-s))) (Real.exp_pos (-μ*s)).le
  rw [← Real.exp_add,show -μ*s + -μ*(t-s) = -μ*t by ring] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ hd,mul_le_mul_of_nonneg_left h₂ hs,
    mul_nonneg hd (Real.exp_pos (-μ*t)).le]

lemma heat_change (p : Model) (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) (v : X) :
    ‖heat p t v-heat p s v‖ ≤ (t-s)/t * ‖v‖ := by
  have hp := div_nonneg (sub_nonneg.mpr hst) ht.le
  rw [← abs_of_nonneg hp,← Real.norm_eq_abs,← norm_smul]
  refine lp.norm_mono (by norm_num) fun j => ?_
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    heat_apply p t ht.le,heat_apply p s hs,← sub_mul,Real.norm_eq_abs,abs_mul]
  rw [abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (exp_change (mu_nonneg p j) hs hst ht) (abs_nonneg _)

lemma heat_change_pair (p : Model) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hT : 0 < T) (v : X) :
    ‖heat p t v-heat p s v‖ ≤ (T-s)/T * ‖v‖ := by
  refine le_trans ?_ (heat_change p hs (hst.trans ht) hT v)
  refine lp.norm_mono (by norm_num) fun j => ?_
  simp only [lp.coeFn_sub,Pi.sub_apply,heat_apply p t (hs.trans hst),heat_apply p s hs,
    heat_apply p T hT.le,← sub_mul,Real.norm_eq_abs,abs_mul]
  have hn := neg_nonpos.mpr (mu_nonneg p j)
  have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst hn)
  have h₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht hn)
  rw [abs_of_nonpos (sub_nonpos.mpr h₁),abs_of_nonpos (sub_nonpos.mpr (h₂.trans h₁))]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (sub_le_sub_right h₂ _)) (abs_nonneg _)

lemma heat_change_residue (hs : 0 ≤ s) (hst : s ≤ t)
    (hq : ∀ r, 0 ≤ r → ‖heat p r q - q‖ ≤ Real.sqrt r * B) :
    ‖heat p t q-heat p s q‖ ≤ Real.sqrt (t-s)*B := by
  have heq : heat p t q-heat p s q = heat p s (heat p (t-s) q-q) := by
    rw [← heatCLM_eq_heat p _ hs (_-_),map_sub,heatCLM_eq_heat,← heat_add p hs
      (sub_nonneg.mpr hst),show s+(t-s) = t by ring,heatCLM_eq_heat]
  rw [heq]
  exact (norm_heat_le p hs _).trans (hq _ (sub_nonneg.mpr hst))

end FoldExit.Incoming
