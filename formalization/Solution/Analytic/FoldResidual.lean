module

public import Solution.Analytic.HeatRemainder

@[expose] public section

/-! # The two scalar residuals of the fold equations -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
variable {Y Y' W : ℝ × X} {F₀ : ℝ × X → ℝ} {ρ : ℝ}

lemma fold_equations (hf : FoldPoint fc n z) :
    meanMap fc n (SmoothGraph.base fc n z) = 0 ∧
    vary (meanMap fc) n (SmoothGraph.base fc n z) = 0 ∧
    1/2 ≤ vary (vary (meanMap fc)) n (SmoothGraph.base fc n z) := by
  obtain ⟨C,hc,h⟩ := extended_control fc.fb.hL fc.fb.gp
  refine ⟨(extended_eq fc.fb.hL n hf.inside).eq_of_nhds.trans hf.zero,?_,?_⟩
  · exact (vary_eq (f := meanMap fc) (n := n)
      ((h n _ (domain_hist hf.inside)).diff (by decide))).trans
        ((extended_mean fc.fb.hL n hf.inside).deriv_eq.trans hf.tangent)
  linarith only [(velocity_variations hf.inside).1,hf.quadratic]

lemma linear_residual (hu : ∀ y ∈ histSet gp, JetBound k F₀ y C) (hk : 2 ≤ k)
    (hx : Y ∈ histSet gp) (hy : Y' ∈ histSet gp)
    (hz : F₀ Y = 0) (he : ‖F₀ Y'‖ ≤ A) (hd : ‖Y'-Y‖ ≤ D)
    (hv : 1/4 ≤ fderiv ℝ F₀ Y W) {Z : ℝ × X}
    (hw : fderiv ℝ F₀ Y Z = 0) (hr : ‖Y'-Y-t • W-Z‖ ≤ R) :
    |t| ≤ 4*(A+C*D^2+C*R) := by
  have hc := (hu _ hx).nonneg
  have hu' : Convex ℝ (histSet gp) := convex_univ.prod (convex_ball 0 _)
  have ht := JetBound.linear_error (d := Y'-Y) hu' hu hk hx
    (by rwa [add_sub_cancel])
  rw [add_sub_cancel,hz,sub_zero] at ht
  have ht' := (norm_sub_le _ _).trans (add_le_add he ht)
  rw [sub_sub_cancel] at ht'
  have hf := (jet_apply (v := Y'-Y-t • W-Z) (hu _ hx) (by omega)).trans
    (mul_le_mul_of_nonneg_left hr hc)
  rw [map_sub,hw,sub_zero,map_sub,map_smul] at hf
  have hf' := (norm_sub_le _ _).trans (add_le_add ht' hf)
  rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,
    Real.norm_of_nonneg (by linarith only [hv] : 0 ≤ fderiv ℝ F₀ Y W)] at hf'
  have h₁ := mul_le_mul_of_nonneg_left hv (abs_nonneg t)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hc
  linarith only [hf',h₁,h₂]

def distanceAt (fc : FoldChartParams p) (n : ℕ) (z z' : Contact) :=
  max |z'.T-z.T| ‖SmoothGraph.base fc 0 z'-SmoothGraph.base fc n z‖

lemma distance_nn (fc : FoldChartParams p) (n : ℕ) (z z' : Contact) :
    0 ≤ distanceAt fc n z z' := (abs_nonneg _).trans (le_max_left _ _)

end FoldExit.Analytic
