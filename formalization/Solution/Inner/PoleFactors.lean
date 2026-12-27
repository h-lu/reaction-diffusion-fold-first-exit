module

public import Solution.Inner.PoleRadius

@[expose] public section

/-! # Remove the simple zero by the continuous divided difference -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}

abbrev Triple := ℝ × ℝ × ℝ

def parameterSet (K : ℝ) : Set Triple :=
  Icc (1/4) K ×ˢ Icc (3/8) 3 ×ˢ Icc 0 radius

def freq (x : Triple) := betaOf x.1 x.2.1
def argument (x : Triple) := -standardAiry.ζ+freq x*x.2.2
def amplitude (x : Triple) := freq x*dslope standardAiry.ai (-standardAiry.ζ) (argument x)
def riccatiFactor (x : Triple) := freq x/x.1 * (deriv standardAiry.ai (argument x)/amplitude x)
def logFactor (x : Triple) := Real.log (scaleOf x.1 x.2.1*amplitude x)

lemma freq_continuous : Continuous freq :=
  (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).comp
    (continuous_fst.mul (continuous_fst.comp continuous_snd))

lemma argument_continuous : Continuous argument :=
  continuous_const.add (freq_continuous.mul (continuous_snd.comp continuous_snd))

lemma amplitude_continuous : Continuous amplitude := by
  have hd : Continuous (dslope standardAiry.ai (-standardAiry.ζ)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases he : y = -standardAiry.ζ
    · rw [he]
      exact continuousAt_dslope_same.mpr (standardAiry_ok.1 _).1.differentiableAt
    exact (continuousAt_dslope_of_ne he).mpr ai_continuous.continuousAt
  exact freq_continuous.mul (hd.comp argument_continuous)

lemma amplitude_eq (x : Triple) :
    x.2.2 * amplitude x = standardAiry.ai (argument x) := by
  have he := sub_smul_dslope standardAiry.ai (-standardAiry.ζ) (argument x)
  rw [standardAiry_ai_neg_ζ,sub_zero,smul_eq_mul,
    show argument x - -standardAiry.ζ=freq x*x.2.2 by unfold argument; ring] at he
  unfold amplitude
  rw [← he]
  ring

lemma freq_pos {x : Triple} (hx : x ∈ parameterSet K) : 0 < freq x :=
  (by norm_num : (0:ℝ) < 1/4).trans_le (beta_lower hx.1.1 hx.2.1.1)

lemma amplitude_pos {x : Triple} (hx : x ∈ parameterSet K) : 0 < amplitude x := by
  rcases hx.2.2.1.eq_or_lt with he|hp
  · have hh : argument x = -standardAiry.ζ := by rw [argument,← he,mul_zero,add_zero]
    rw [amplitude,hh,dslope_same]
    exact mul_pos (freq_pos hx) standardAiry_deriv_pos
  have hv : 0 < standardAiry.ai (argument x) :=
    standardAiry_ok.2.2.2.2.2.2 _ (lt_add_of_pos_right _ (mul_pos (freq_pos hx) hp))
  rw [← amplitude_eq] at hv
  exact pos_of_mul_pos_right hv hp.le

end FoldExit.Inner
