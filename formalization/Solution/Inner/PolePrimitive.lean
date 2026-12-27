module

public import Solution.Inner.WeightedPole

@[expose] public section

/-! # Logarithmic growth of the weighted first correction -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}

def poleStart (K C : ℝ) := (C*radius)^2*(leftCost K*(-64)^2)
def primitiveCost (K C : ℝ) := poleStart K C + C^2*poleForce K C*(radius+1)

lemma primitiveCost_pos (hk : 0 < K) (hc : 0 < C) : 0 < primitiveCost K C := by
  have := radius_pos
  have := leftCost_pos hk
  have := poleForce_pos hk hc
  unfold primitiveCost poleStart
  positivity

lemma PoleControl.start (h : PoleControl q C) (u : q.bounded K) :
    |polePrimitive q (-64)| ≤ poleStart K C := by
  have hs : (-64:ℝ) ∈ Ico (-64) q.pole := ⟨le_rfl,(by norm_num : (-64:ℝ) ≤ 0).trans_lt u.delay⟩
  have hy := (h.values _ hs).2.1.trans (mul_le_mul_of_nonneg_left (pole_bounds u hs).1.2 h.pos.le)
  have hx : 0 < q.Y (-64) := yFun_pos u.kpos u.npos hs.2
  rw [polePrimitive,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (pow_le_pow_left₀ hx.le hy 2) (u.z_left (le_refl (-64))) (abs_nonneg _)
    (sq_nonneg _)

lemma PoleControl.primitive (h : PoleControl q C) (u : q.bounded K)
    (hs : s ∈ Ico (-64) q.pole) :
    |polePrimitive q s| ≤ primitiveCost K C*logWeight (q.pole-s) := by
  have hr := radius_pos
  have hk := u.pos
  have hc := h.pos
  have hp : 0 < q.pole+64 := by have hv : 0 < q.pole := u.delay; positivity
  have h₀ := (Real.log_le_sub_one_of_pos hp).trans (by linarith only [pole_radius u] :
    q.pole+64-1 ≤ radius)
  have h₁ := poleForce_pos hk hc
  have h₂ := mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add.mpr (show Real.log (q.pole+64) ≤
      radius+|Real.log (q.pole-s)|+Real.log (q.pole-s) by
      linarith only [h₀,neg_le_abs (Real.log (q.pole-s))]))
    (show 0 ≤ C^2*poleForce K C by positivity)
  have h₃ := abs_sub_abs_le_abs_sub (polePrimitive q s) (polePrimitive q (-64))
  have h₄ : 0 ≤ poleStart K C := (abs_nonneg _).trans (h.start u)
  have h₅ : 0 ≤ C^2*poleForce K C*radius := by positivity
  unfold primitiveCost logWeight
  linarith only [h₃,h.start u,(h.delta u hs).trans h₂,
    mul_nonneg h₄ (abs_nonneg (Real.log (q.pole-s))),
    mul_nonneg h₅ (abs_nonneg (Real.log (q.pole-s))),
    show 0 ≤ C^2*poleForce K C by positivity]

end FoldExit.Inner
