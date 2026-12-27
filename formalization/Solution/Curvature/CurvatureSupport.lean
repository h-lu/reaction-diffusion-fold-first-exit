module

public import Solution.Curvature.CurvatureFactor

public section

/-! # Nonvanishing for high frequencies, including degeneracy of the leading coefficients -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Curvature
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
open FoldExit.Sensitivity FoldExit.Correction
variable {W : Domain ip B m}
open FoldExit.Tails
open FoldExit.Homogeneous
variable {φ : Reaction} {h : State} {Y Z₁ Z₂ : ℝ → X}

lemma frequency_limit (hl : 0 < p.L) : Tendsto (μ p) atTop atTop := by
  have h₁ := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const Real.pi_pos
  exact (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp (h₁.atTop_div_const hl)

lemma curvature_nonzero (hl : 0 < p.L) :
    ∀ᶠ j in atTop, curvature p j ≠ 0 := by
  have ht := (frequency_limit hl).inv_tendsto_atTop
  by_cases hv : dy (dy p.f) 0 = 0
  · by_cases hu : dy (dx p.f) 0 = 0
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
      rw [curvature,hv,hu,zero_mul,sub_zero,zero_div,add_zero]
      exact pow_ne_zero _ (inv_ne_zero (mu_pos hl hj).ne')
    filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ne_nhds (Ne.symm hu))] with j hj hn
    rw [curvature,hv,zero_div,add_zero,sq,← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hn) (inv_ne_zero (mu_pos hl hj).ne')
  have hc : Continuous (fun r : ℝ => r^2-dy (dx p.f) 0*r+dy (dy p.f) 0/2) := by fun_prop
  exact ((hc.tendsto _).comp ht).eventually (eventually_ne_nhds (by
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,zero_add]
    exact div_ne_zero hv (by norm_num)))

end FoldExit.Curvature
