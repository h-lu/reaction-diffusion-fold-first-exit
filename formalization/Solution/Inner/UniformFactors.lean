module

public import Solution.Inner.PoleFactors

public section

/-! # Compactness bounds independent of rank for all regularized factors -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}

lemma factor_continuity (K : ℝ) :
    ContinuousOn riccatiFactor (parameterSet K) ∧ ContinuousOn logFactor (parameterSet K) := by
  have hc : Continuous (fun x : Triple => scaleOf x.1 x.2.1) :=
    continuous_const.mul ((Real.continuous_rpow_const
      (by norm_num : (0:ℝ) ≤ 1/4)).comp freq_continuous)
  constructor
  · exact ((freq_continuous.continuousOn (s := parameterSet K)).div continuous_fst.continuousOn
      (fun _ hx => ((by norm_num : (0:ℝ) < 1/4).trans_le hx.1.1).ne')).mul
      ((ai_deriv_continuous.comp argument_continuous).continuousOn.div
        amplitude_continuous.continuousOn (fun _ hx => (amplitude_pos hx).ne'))
  exact (hc.mul amplitude_continuous).continuousOn.log fun x hx =>
    (mul_pos (show 0 < scaleOf x.1 x.2.1 by
      have hb : 0 < betaOf x.1 x.2.1 := freq_pos hx
      unfold scaleOf
      positivity) (amplitude_pos hx)).ne'

lemma factor_bounds (K : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ x ∈ parameterSet K, amplitude x ≤ C ∧ (amplitude x)⁻¹ ≤ C ∧
      |riccatiFactor x| ≤ C ∧ |logFactor x| ≤ C ∧ freq x ≤ C := by
  let f := fun x => 1+amplitude x+(amplitude x)⁻¹+|riccatiFactor x|+|logFactor x|+freq x
  have hc : IsCompact (parameterSet K) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨hr,hl⟩ := factor_continuity K
  have ha := amplitude_continuous.continuousOn (s := parameterSet K)
  have hf : ContinuousOn f (parameterSet K) :=
    ((((continuousOn_const.add ha).add (ha.inv₀ (fun _ hx => (amplitude_pos hx).ne'))).add
      hr.abs).add hl.abs).add freq_continuous.continuousOn
  obtain ⟨C,hC⟩ := (hc.image_of_continuousOn hf).bddAbove
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro x hx
  have hu : f x ≤ max 1 C := (hC (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  unfold f at hu
  have h₁ := amplitude_pos hx
  have h₂ := inv_pos.mpr h₁
  have h₃ := freq_pos hx
  have h₄ := abs_nonneg (riccatiFactor x)
  have h₅ := abs_nonneg (logFactor x)
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

end FoldExit.Inner
