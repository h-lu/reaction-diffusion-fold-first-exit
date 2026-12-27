module

public import Solution.Inner.CutReciprocal

@[expose] public section

/-! # Time and slow-field logarithms at the actual departing mean -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}
variable {x y z v P D N A T : ℝ}
variable {u δ : ℝ → ℝ}

def timeMatchCost (K C L : ℝ) := 2*ratioCost K C L^2+linearCost K C L+
  |clockCost K C L|+16*K*(2*ratioCost K C L)

theorem CutEstimate.time (h : CutEstimate q e a K C L s u)
    (p : PoleControl q C) (j : JetRange K C L D) (hd : a^16 ≤ D)
    (hc : q.poleLimit A) :
    let b := η e*u s
    |(s-q.pole)/η e+1/(q.k*b)+q.c/q.k^2*Real.log b -
      ell e*(q.shift-q.c/q.k^2) - A| ≤ timeMatchCost K C L*a^6 := by
  intro b
  have h₀ := j.time h.coeff p (show q.pole-s ∈ Ioc 0 D from ⟨h.jet.gap,h.atCut.trans_le hd⟩) hc
  have h₁ := h.linear
  have h₂ := h.quadratic
  have h₃ : |poleClock q s-A| ≤ |clockCost K C L| * a^6 := h₀.trans (by
    rw [h.atCut]
    exact mul_le_mul (le_abs_self _) (h.powers.order (by decide))
      (pow_nonneg h.powers.pos.le _) (abs_nonneg _))
  have h₄ := mul_le_mul (cubic_ratio h.coeff) h.logarithm (abs_nonneg _)
    (by have := h.coeff.pos; positivity)
  rw [← abs_mul] at h₄
  rw [poleClock] at h₃
  unfold b timeMatchCost
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]

def slowMatchCost (K C L : ℝ) := 4*(L+2*ratioCost K C L)

theorem CutEstimate.slow (h : CutEstimate q e a K C L s u) :
    let b := η e*u s
    |q.logTerm e s-Real.log b/q.k-ell e/(2*q.k)+Real.log (q.normalization/q.k)/q.k|
      ≤ slowMatchCost K C L*a^6 := by
  intro b
  have hk := h.coeff.kpos
  have hr := h.jet.gap
  have hn := norm_ai_pos h.coeff
  have hv : |logYFun q.k q.ν s-Real.log (q.pole-s)-Real.log q.normalization| ≤ L*a^6 := by
    refine h.jet.field.trans ?_
    rw [h.atCut,← pow_mul]
    exact mul_le_mul_of_nonneg_left (h.powers.order (by decide)) h.jet.pos.le
  have he : q.logTerm e s-Real.log b/q.k-ell e/(2*q.k)+Real.log (q.normalization/q.k)/q.k =
    -((logYFun q.k q.ν s-Real.log (q.pole-s)-Real.log q.normalization)+
      (Real.log b+ell e+Real.log (q.k*(q.pole-s))))/q.k := by
    rw [ScalarData.logTerm,airyLog,Real.log_div hn.ne' hk.ne',Real.log_mul hk.ne' hr.ne']
    ring
  rw [he,neg_div,abs_neg]
  exact (abs_ratio ((abs_add_le _ _).trans (add_le_add hv h.logarithm)) h.coeff.fold.1).trans_eq
    (by unfold slowMatchCost; ring)

end FoldExit.Inner
