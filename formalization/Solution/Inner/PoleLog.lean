module

public import Solution.Inner.PoleCorrection

@[expose] public section

/-! # Logarithms on the interval truncated at distance a¹⁶ -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}

def fieldLogCost (C : ℝ) := 64+4*(radius+16+C)

lemma Scale.truncated_log (h : Scale e a) (hr : r ∈ Icc (a^16) radius) :
    |Real.log r| ≤ (radius+16)*a⁻¹ := by
  have ha := h.pos
  have hh : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr h.unit
  have h₁ := Real.log_le_log (pow_pos ha 16) hr.1
  rw [Real.log_pow] at h₁
  push_cast at h₁
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at h₂
  have h₃ := Real.log_le_sub_one_of_pos ((pow_pos ha 16).trans_le hr.1)
  have h₄ := mul_le_mul_of_nonneg_left hh radius_pos.le
  rw [abs_le]
  constructor <;> linarith only [hh,h₁,h₂,h₃,hr.2,h₄,radius_pos]

lemma Scale.pole_logs (h : Scale e a) (u : q.bounded K) (p : PoleControl q C)
    (hs : s ∈ Ico (-64) q.pole) (hd : a^16 ≤ q.pole-s) :
    |q.logTerm e s| ≤ fieldLogCost C*a⁻¹ ∧
    (q.pole-s)^2*|q.first e s| ≤ poleFirst K C*(radius+49)*a⁻¹ := by
  have hl := h.truncated_log ⟨hd,(pole_bounds u hs).1.2⟩
  have hi := (one_le_inv₀ h.pos).mpr h.unit
  constructor
  · have ht := abs_ratio ((p.values _ hs).2.2.2.trans
      (add_le_add hl (le_mul_of_one_le_right p.pos.le hi))) u.fold.1
    have hu : |-ell e/(2*q.k)| ≤ 64*a⁻¹ := by
      have h₀ := u.kpos
      rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*q.k),div_le_iff₀ (by positivity)]
      linarith only [h.log,mul_le_mul_of_nonneg_right u.fold.1 (zero_le_one.trans hi)]
    exact (abs_sub _ _).trans ((add_le_add hu ht).trans_eq (by unfold fieldLogCost; ring))
  rw [mul_assoc]
  exact (p.first u hs e).trans (mul_le_mul_of_nonneg_left
    (by unfold logWeight; linarith only [hl,h.log,hi]) (poleFirst_pos u.pos p.pos).le)

end FoldExit.Inner
