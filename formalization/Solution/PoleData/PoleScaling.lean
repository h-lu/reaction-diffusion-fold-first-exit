module

public import Solution.PoleData.UnitLimit

@[expose] public section

/-! # Dilation to a fixed pole and the change of logarithmic normalization -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.PoleData
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp FoldExit.CoeffError
open MeasureTheory
variable {q q' : ScalarData} {k μ t s r c m d b A C M K L x y : ℝ}
variable {ι : Type} {s₀ a₁ a₂ b₁ b₂ : ι → ℝ} {Q Q' : ι → ScalarData}

abbrev frequency (q : ScalarData) := betaOf q.k q.ν
abbrev slopeRatio (q : ScalarData) := frequency q/q.k
abbrev cubicScale (q : ScalarData) := q.c*(slopeRatio q)^3
abbrev constantMode (q : ScalarData) :=
  q.b+q.χ-((1/4:ℝ)*Real.log (frequency q))*(q.d/q.k)
abbrev normal (q : ScalarData) :=
  unit (cubicScale q) (q.m/q.k) (q.d/q.k) (constantMode q)

lemma frequency_one : betaOf 1 1 = 1 := by simp [betaOf,η]

lemma dilate_left (hk : 0 < q.k) (hv : 0 < q.ν) (hs : s < q.pole) :
    frequency q*s < delayOf 1 1 := by
  rw [delayOf,frequency_one,div_one]
  exact (lt_div_iff₀' (betaOf_pos hk hv)).mp hs

lemma y_scale (q : ScalarData) (s : ℝ) :
    yFun q.k q.ν s = yFun 1 1 (frequency q*s) := by
  simp [yFun,frequency_one,frequency]

lemma w_scale (q : ScalarData) (s : ℝ) :
    wFun q.k q.ν s = slopeRatio q * wFun 1 1 (frequency q*s) := by
  rw [wFun,wFun,y_scale q s,frequency_one]
  simp [slopeRatio,frequency]

lemma log_scale (hk : 0 < q.k) (hv : 0 < q.ν) (hs : s < q.pole) :
    logYFun q.k q.ν s =
      logYFun 1 1 (frequency q*s) + (1/4:ℝ)*Real.log (frequency q) := by
  have hb := betaOf_pos hk hv
  have hy := yFun_pos hk hv hs
  rw [logYFun,logYFun,← y_scale q s,scaleOf,scaleOf,frequency_one,Real.one_rpow,mul_one]
  rw [Real.log_mul (by positivity) hy.ne',Real.log_mul (by positivity) hy.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_rpow hb]
  unfold frequency
  ring

lemma source_scale (hk : 0 < q.k) (hv : 0 < q.ν) (hs : s < q.pole) :
    scalarIntegrand q.k q.ν q.c q.m q.d q.b q.χ s =
      reference (cubicScale q) (q.m/q.k) (q.d/q.k) (constantMode q) (frequency q*s) := by
  simp only [reference,scalarIntegrand,rFun]
  rw [w_scale q s,log_scale hk hv hs,y_scale q s]
  unfold cubicScale constantMode slopeRatio
  ring

end FoldExit.PoleData
