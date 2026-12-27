module

public import Solution.Inner.DampedMean

@[expose] public section

/-! # Polynomial initial size of the defect in the first correction -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

def leftFirst (K : ℝ) := leftCost K+32*(6*K)*(25*K+3)

lemma Scale.first_left (h : Scale e a) (hq : q.bounded K)
    (hs : s ∈ Icc (-length a) (-64)) : |q.first e s| ≤ leftFirst K*(a^10)⁻¹ := by
  obtain ⟨hw,hs₀,_,hz,_⟩ := h.left_data hq hs
  have ha := h.pos
  have hk := hq.pos
  have h₁ : |deriv q.W s| ≤ (25*K+3)*(a^4)⁻¹ := by
    rw [(w_deriv hq (hq.before (by linarith only [hs.2] : s ≤ 0))).deriv]
    have hw' := pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs,show (5*(a^2)⁻¹)^2 = 25*(a^4)⁻¹ by field_simp; ring] at hw'
    have h₂ : |q.k*q.W s^2| ≤ K*(25*(a^4)⁻¹) := by
      rw [abs_mul,abs_of_pos hq.kpos,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul hq.fold.2 hw' (sq_nonneg _) hk.le
    have h₃ : |q.ν*s| ≤ 3*(a^4)⁻¹ := by
      rw [abs_mul,abs_of_pos hq.npos]
      exact mul_le_mul hq.drift.2 hs₀ (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans ((add_le_add h₂ h₃).trans_eq (by ring))
  have h₂ : |ell e*q.shift*deriv q.W s| ≤ 32*(6*K)*(25*K+3)*(a^5)⁻¹ := by
    rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul h.log (shift_bound hq) (abs_nonneg _) (by positivity))
      h₁ (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  change |q.Z s-ell e*q.shift*deriv q.W s| ≤ _
  rw [leftFirst,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hz.trans (mul_le_mul_of_nonneg_left
    (h.inv_le (by decide)) (leftCost_pos hk).le)) (h₂.trans (mul_le_mul_of_nonneg_left
      (h.inv_le (by decide)) (by positivity))))

lemma Comparison.defect_initial (h : Comparison q e a K t u δ) (l : LeftRange a K)
    (hs : s ∈ Icc (-length a/2) t) (hs' : s ≤ -64) :
    |q.defect e u s| ≤ (dampedMean K+leftFirst K)*(a^10)⁻¹ := by
  have hp := h.powers
  have ha := hp.pos
  rw [ScalarData.defect,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ (hp.first_left h.coeff
    ⟨by linarith only [hs.1,l.long],hs'⟩))
  rw [abs_div,abs_of_pos (eta_positive hp.eps),hp.eta]
  exact (div_le_div_of_nonneg_right (h.damped l hs hs') (pow_nonneg ha.le 32)).trans_eq
    (by field_simp)

end FoldExit.Inner
