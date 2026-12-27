module

public import Solution.Inner.PowerBounds

@[expose] public section

/-! # Airy estimates on the growing part of the negative interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

def leftLog (K : ℝ) := 64+4*(4*K+2)

lemma shift_log (h : Scale e a) (hq : q.bounded K) :
    |-ell e/(2*q.k)| ≤ 64*(a^8)⁻¹ := by
  have hl := h.log.trans (mul_le_mul_of_nonneg_left
    (show a⁻¹ ≤ (a^8)⁻¹ by simpa using h.inv_le (by decide : 1 ≤ 8)) (by norm_num))
  have hv := hq.kpos
  rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*q.k),div_le_iff₀ (by positivity)]
  linarith only [hl,mul_le_mul_of_nonneg_right hq.fold.1 (zero_le_one.trans (h.inv_order 8))]

lemma Scale.left_data (h : Scale e a) (hq : q.bounded K)
    (hs : s ∈ Icc (-length a) (-64)) :
    |q.W s| ≤ 5*(a^2)⁻¹ ∧ |s| ≤ (a^4)⁻¹ ∧ |q.logTerm e s| ≤ leftLog K*(a^8)⁻¹ ∧
      |q.Z s| ≤ leftCost K*(a^8)⁻¹ ∧
      |q.rhs e s| ≤ (leftCost K+64*K)*(a^8)⁻¹ := by
  have hp := h.pos
  have hk := hq.pos
  have ht : 1 ≤ -s := by linarith only [hs.2]
  have ht' : -s ≤ length a := by linarith only [hs.1]
  have h₂ : (-s)^2 ≤ (a^8)⁻¹ := by
    refine (pow_le_pow_left₀ (zero_le_one.trans ht) ht' 2).trans_eq ?_
    rw [length,inv_pow,← pow_mul]
  have hw := (hq.negative ht).2
  have hlog := hq.log_left ht
  have hr := hq.force_left ht
  rw [neg_neg] at hw hlog hr
  have h₁ := shift_log h hq
  refine ⟨hw.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt ht').trans_eq h.sqrt_length)
    (by norm_num)),by rw [abs_of_nonpos (by linarith only [hs.2] : s ≤ 0)]; exact ht',?_,?_,?_⟩
  · have hl := abs_ratio (hlog.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) hq.fold.1
    exact (abs_sub _ _).trans ((add_le_add h₁ hl).trans_eq (by unfold leftLog; ring))
  · rw [neg_sq] at h₂
    exact (hq.z_left hs.2).trans (mul_le_mul_of_nonneg_left h₂ (leftCost_pos hk).le)
  have he : q.rhs e s = rFun q.k q.ν q.c q.m q.d q.b q.χ s + (-ell e/(2*q.k))*q.d := by
    unfold ScalarData.rhs residual airyLog rFun
    dsimp only
    ring
  rw [he]
  have hu := mul_le_mul h₁ hq.slope (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hu
  exact (abs_add_le _ _).trans ((add_le_add
    (hr.trans (mul_le_mul_of_nonneg_left h₂ (leftCost_pos hk).le)) hu).trans_eq (by ring))

end FoldExit.Inner
