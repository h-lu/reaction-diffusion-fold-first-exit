module

public import Solution.Inner.UniformFactors

public section

/-! # Exact recovery of the Airy functions from their regularized factors -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}

lemma pole_argument (h : q.bounded K) (s : ℝ) :
    argument (q.k,q.ν,q.pole-s) = -betaOf q.k q.ν*s := by
  have hb := betaOf_pos h.kpos h.npos
  change -standardAiry.ζ+betaOf q.k q.ν*(standardAiry.ζ/betaOf q.k q.ν-s) = _
  rw [mul_sub,mul_div_cancel₀ _ hb.ne']
  ring

lemma factors_eq (h : q.bounded K) (hs : s < q.pole) :
    let r := q.pole-s
    let x := (q.k,q.ν,r)
    q.Y s = r*amplitude x ∧ r*q.W s = riccatiFactor x ∧
      logYFun q.k q.ν s = Real.log r+logFactor x := by
  intro r x
  have ha : argument x = -betaOf q.k q.ν*s := pole_argument h s
  have hy : q.Y s = r*amplitude x := (amplitude_eq x).trans
    (congrArg standardAiry.ai ha) |>.symm
  have hp : 0 < r := sub_pos.mpr hs
  have hv : 0 < q.Y s := yFun_pos h.kpos h.npos hs
  have hf : 0 < amplitude x := pos_of_mul_pos_right (hy ▸ hv) hp.le
  refine ⟨hy,?_,?_⟩
  · change r*(betaOf q.k q.ν/q.k*(deriv standardAiry.ai (-betaOf q.k q.ν*s)/q.Y s)) =
      betaOf q.k q.ν/q.k*(deriv standardAiry.ai (argument x)/amplitude x)
    rw [ha,hy]
    field_simp
  change Real.log (scaleOf q.k q.ν*q.Y s) =
    Real.log r+Real.log (scaleOf q.k q.ν*amplitude x)
  have hb := betaOf_pos h.kpos h.npos
  have hc : 0 < scaleOf q.k q.ν := by unfold scaleOf; positivity
  rw [hy,mul_left_comm,Real.log_mul hp.ne' (mul_pos hc hf).ne']

end FoldExit.Inner
