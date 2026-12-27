module

public import Solution.Inner.InnerWindow

@[expose] public section

/-! # Elementary logarithm and reciprocal estimates near one -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}
variable {x y z v P D N A T : ℝ}

lemma ratio_half (h : |x-1| ≤ y) (hy : y ≤ 1/2) : x ∈ Icc (1/2) 2 := by
  rw [abs_le] at h
  constructor <;> linarith only [h.1,h.2,hy]

lemma ratio_log (h : |x-1| ≤ y) (hy : y ≤ 1/2) : |Real.log x| ≤ 2*y := by
  have hp := (ratio_half h hy).1
  have hx : 0 < x := by linarith only [hp]
  have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h₁
  have h₂ : x⁻¹-1 ≤ 2*y := by
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hx]
    linarith only [(abs_le.mp h).1,mul_le_mul_of_nonneg_left hp ((abs_nonneg _).trans h)]
  rw [abs_le]
  constructor
  · linarith only [h₁,h₂]
  linarith only [Real.log_le_sub_one_of_pos hx,(abs_le.mp h).2,(abs_nonneg _).trans h]

def slopeAi := deriv standardAiry.ai (-standardAiry.ζ)

lemma slopeAi_pos : 0 < slopeAi := standardAiry_deriv_pos

def ScalarData.normalization (q : ScalarData) :=
  scaleOf q.k q.ν * slopeAi * betaOf q.k q.ν

lemma norm_ai_pos (u : q.bounded K) : 0 < q.normalization := by
  have := betaOf_pos u.kpos u.npos
  have := slopeAi_pos
  unfold ScalarData.normalization scaleOf
  positivity

lemma relative_log (u : q.bounded K) (hr : 0 < r)
    (hy : |slopeAi*betaOf q.k q.ν*r/q.Y s-1| ≤ x) (hx : x ≤ 1/2)
    (hs : s < q.pole) :
    |logYFun q.k q.ν s-Real.log r-Real.log q.normalization| ≤ 2*x := by
  have ha : 0 < q.Y s := yFun_pos u.kpos u.npos hs
  have hb := betaOf_pos u.kpos u.npos
  have hd := slopeAi_pos
  have hc : 0 < scaleOf q.k q.ν := by unfold scaleOf; positivity
  have hf := ratio_log hy hx
  rw [Real.log_div (by positivity) ha.ne',Real.log_mul (by positivity) hr.ne',
    Real.log_mul hd.ne' hb.ne'] at hf
  change |Real.log (scaleOf q.k q.ν*q.Y s)-Real.log r-
    Real.log (scaleOf q.k q.ν*slopeAi*betaOf q.k q.ν)| ≤ _
  rw [Real.log_mul hc.ne' ha.ne',Real.log_mul (by positivity) hb.ne',
    Real.log_mul hc.ne' hd.ne',← abs_neg]
  exact le_trans (le_of_eq (congrArg abs (by ring))) hf

end FoldExit.Inner
