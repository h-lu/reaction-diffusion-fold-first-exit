module

public import Solution.Incoming.DyadicHeat

@[expose] public section

/-! # Terminal velocity after removal of the leading square root -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {s t T y B M d : ℝ} {q : X} {V : ℝ → X}

def correctedVelocity (V : ℝ → X) (q : X) (T d : ℝ) := V (T-d) + Real.sqrt d • q

lemma VelocityArc.dyadic (h : VelocityArc p V q s T B M) (hd : 0 < d) (h₂ : 2*d ≤ T-s) :
    ‖correctedVelocity V q T d - heat p d (correctedVelocity V q T (2*d))‖ ≤
      (M+2*B)*d := by
  have h₁ := h.step (a := T-2*d) (t := T-d) (by linarith only [h₂])
    (by linarith only [hd]) (sub_le_self _ hd.le)
  rw [sub_sub_cancel,sub_sub_cancel,show T-d-(T-2*d) = d by ring] at h₁
  have he : correctedVelocity V q T d - heat p d (correctedVelocity V q T (2*d)) =
      V (T-d) - heat p d (V (T-2*d) + (Real.sqrt (2*d)-Real.sqrt d) • q) +
        Real.sqrt d • (q - heat p d q) := by
    simp only [correctedVelocity,← heatCLM_eq_heat p d hd.le,map_add,map_smul,map_sub,
      sub_smul,smul_sub]
    abel
  have h₃ : ‖Real.sqrt d • (q - heat p d q)‖ ≤ d*B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left (h.heat_bound _ hd.le) (Real.sqrt_nonneg _)).trans_eq
      (by rw [← mul_assoc,Real.mul_self_sqrt hd.le])
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₃).trans_eq (by ring))

def arcCost (b B M Q : ℝ) :=
  max (2*(M+Q)/b) (2*(M+2*B)/dyadicGap)

lemma arcCost_nonneg {b Q : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hQ : 0 ≤ Q) :
    0 ≤ arcCost b B M Q := le_trans (by positivity) (le_max_left _ _)

lemma VelocityArc.heat_modulus (h : VelocityArc p V q s T B M) {b Q : ℝ}
    (hb : 0 < b) (hb' : 2*b ≤ T-s) (hT : T-s ≤ 1)
    (hM : 0 ≤ M) (hQ : ‖q‖ ≤ Q) (hd : d ∈ Ioc (0:ℝ) (T-s)) :
    ‖heat p d (correctedVelocity V q T d) - correctedVelocity V q T d‖ ≤
      arcCost b B M Q * d^(3/4:ℝ) := by
  let A := arcCost b B M Q
  have h₀ := (norm_nonneg _).trans hQ
  have hA : 0 ≤ A := arcCost_nonneg hb hM h₀
  have h₁ : 2*(M+2*B) ≤ dyadicGap*A :=
    (div_le_iff₀' dyadicGap_pos).mp (le_max_right _ _)
  refine dyadic_induction (f := fun x =>
    ‖heat p x (correctedVelocity V q T x)-correctedVelocity V q T x‖) hd hT hA h₁ ?_
  intro x hx
  have hp := hd.1.trans_le hx.1
  have hu := hx.2.trans hT
  by_cases h₂ : 2*x ≤ T-s
  · right
    refine ⟨h₂,(dyadic_heat p hp.le _ _).trans (add_le_add ?_ le_rfl)⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.dyadic hp h₂) (by norm_num)
  left
  have hx' : b ≤ x := by linarith only [hb',h₂]
  have hv : ‖correctedVelocity V q T x‖ ≤ M+Q := by
    refine (norm_add_le _ _).trans (add_le_add
      (h.size (T-x) ⟨by linarith only [hx.2],sub_le_self _ hp.le⟩) ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hu)).trans hQ
  have ha : 2*(M+Q) ≤ A*b := (div_le_iff₀ hb).mp (le_max_left _ _)
  have hy : x ≤ x^(3/4:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hp hu (by norm_num : (3/4:ℝ) ≤ 1)
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_heat_le _ hp.le _).trans hv) hv).trans ?_)
  rw [← two_mul]
  exact ha.trans (mul_le_mul_of_nonneg_left (hx'.trans hy) hA)

theorem VelocityArc.terminal (h : VelocityArc p V q s T B M) {b Q : ℝ}
    (hb : 0 < b) (hb' : 2*b ≤ T-s) (hT : T-s ≤ 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hQ : ‖q‖ ≤ Q) (hd : d ∈ Ioc (0:ℝ) (T-s)) :
    ‖V (T-d) + Real.sqrt d • q - V T‖ ≤ (arcCost b B M Q + (M+B)) * d^(3/4:ℝ) := by
  have h₁ := h.heat_modulus hb hb' hT hM hQ hd
  rw [norm_sub_rev] at h₁
  have h₂ := h.step (a := T-d) (t := T) (by linarith only [hd.2]) (sub_le_self _ hd.1.le) le_rfl
  rw [sub_sub_cancel,sub_self,Real.sqrt_zero,sub_zero,norm_sub_rev] at h₂
  have hy : d ≤ d^(3/4:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hd.1 (hd.2.trans hT) (by norm_num : (3/4:ℝ) ≤ 1)
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (heat p d (correctedVelocity V q T d)) _).trans
    (add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_left hy (add_nonneg hM hB))))

end FoldExit.Incoming
