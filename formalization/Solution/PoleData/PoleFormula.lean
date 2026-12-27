module

public import Solution.PoleData.PoleDilation

@[expose] public section

/-! # The Airy time constant in terms of four fixed limits -/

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

lemma clock_algebra {z w v : ℝ} (hb : 0 < b) (hk : 0 < k) :
    -(b⁻¹*z)/(b^2/k*v)+c/k^2*(x+w) =
      k/b^3*(-z/v+c*(b/k)^3/1^2*w) + c/k^2*x := by
  rw [div_eq_mul_inv (-(b⁻¹*z)),mul_inv,div_eq_mul_inv (-z)]
  field_simp
  ring

lemma clock_scale (hk : 0 < q.k) (hv : 0 < q.ν) (hs : s < q.pole)
    (hw : 0 < wFun 1 1 (frequency q*s)) :
    inverseClock q s =
      q.k/(frequency q)^3*inverseClock (normal q) (frequency q*s) +
      q.c/q.k^2*Real.log (slopeRatio q) := by
  rw [inverseClock,primitive_scale hk hv hs,derivative_scale hk hv hs,
    ScalarData.W,w_scale q s,Real.log_mul (div_pos (betaOf_pos hk hv) hk).ne' hw.ne']
  exact clock_algebra (z := (normal q).Z (frequency q*s)) (w := Real.log (wFun 1 1 (frequency q*s)))
    (v := deriv (wFun 1 1) (frequency q*s)) (betaOf_pos hk hv) hk

def formula (u : Modes) (q : ScalarData) :=
  q.k/(frequency q)^3*u.evaluate (cubicScale q) (q.m/q.k) (q.d/q.k) (constantMode q) +
  q.c/q.k^2*Real.log (slopeRatio q)

lemma formula_limit (u : Modes) (hk : 0 < q.k) (hv : 0 < q.ν) : q.poleLimit (formula u q) := by
  have ht := dilate_filter hk hv
  have hw := (wFun_pole_bounds one_pos one_pos).1.comp ht
  have h₁ : Tendsto (inverseClock (normal q)) (𝓝[<] (delayOf 1 1))
      (𝓝 (u.evaluate (cubicScale q) (q.m/q.k) (q.d/q.k) (constantMode q))) := u.limit _ _ _ _
  have hf := ((h₁.comp ht).const_mul (q.k/(frequency q)^3)).add_const (q.c/q.k^2*Real.log (slopeRatio q))
  refine hf.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin,hw.eventually (eventually_gt_atTop 0)] with s hs hh
  exact (clock_scale hk hv hs hh).symm

theorem constant_formula (u : Modes) (hk : 0 < q.k) (hv : 0 < q.ν)
    (hA : q.poleLimit A) : A = formula u q :=
  tendsto_nhds_unique hA (formula_limit u hk hv)

end FoldExit.PoleData
