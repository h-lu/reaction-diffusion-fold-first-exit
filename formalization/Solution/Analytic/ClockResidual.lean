module

public import Solution.Analytic.FoldResidual

public section

/-! # Linearized contact time and critical mean -/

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

lemma clock_residual (hf : FoldPoint fc n z) (hf' : FoldPoint fc 0 z')
    (hn : 3/8 ≤ ν p n (buildChart fc n) z)
    (hg : JetGap fc.fb.hL fc.fb.gp n z'.v z'.V (critical (buildChart fc 0) z') ρ A)
    (hu : ∀ y ∈ histSet fc.fb.gp, JetBound 4 (meanMap fc n) y C)
    (hr : ‖z'.v-z.v-(z'.T-z.T) • z.V‖ ≤ R) :
    |z'.T-z.T| ≤ 4*(A+C*(distanceAt fc n z z')^2+C*R) := by
  have he : ‖meanMap fc n (SmoothGraph.base fc 0 z')‖ ≤ A := by
    have ht := hg.zero
    change ‖meanMap fc n (SmoothGraph.base fc 0 z')-meanMap fc 0 (SmoothGraph.base fc 0 z')‖ ≤ A at ht
    rwa [(fold_equations hf').1,sub_zero] at ht
  let a := critical (buildChart fc 0) z'-critical (buildChart fc n) z
  rw [ν,velocity_direction hf.inside] at hn
  refine linear_residual (W := (0,z.V)) (Z := a • ((1:ℝ),(0:X))) hu (by decide)
    (domain_hist hf.inside) (domain_hist hf'.inside) (fold_equations hf).1 he
    (le_max_right _ _) ((by norm_num : (1:ℝ)/4 ≤ 3/8).trans hn) ?_ ?_
  · rw [map_smul,show fderiv ℝ (meanMap fc n) (SmoothGraph.base fc n z) (1,0) = 0 from
      (fold_equations hf).2.1,smul_zero]
  simpa [SmoothGraph.base,a,Prod.norm_def] using hr

lemma mean_residual (hf : FoldPoint fc n z) (hf' : FoldPoint fc 0 z')
    (hg : JetGap fc.fb.hL fc.fb.gp n z'.v z'.V (critical (buildChart fc 0) z') ρ A)
    (hu : ∀ y ∈ histSet fc.fb.gp, JetBound 3 (vary (meanMap fc) n) y C)
    (hr : ‖z'.v-z.v‖ ≤ R) :
    |critical (buildChart fc 0) z'-critical (buildChart fc n) z| ≤
      4*(A+C*(distanceAt fc n z z')^2+C*R) := by
  have he : ‖vary (meanMap fc) n (SmoothGraph.base fc 0 z')‖ ≤ A := by
    have ht := hg.first
    change ‖vary (meanMap fc) n (SmoothGraph.base fc 0 z')-
      vary (meanMap fc) 0 (SmoothGraph.base fc 0 z')‖ ≤ A at ht
    rwa [(fold_equations hf').2.1,sub_zero] at ht
  refine linear_residual (W := (1,0)) (Z := 0) hu (by decide)
    (domain_hist hf.inside) (domain_hist hf'.inside) (fold_equations hf).2.1 he
    (le_max_right _ _) ((by norm_num : (1:ℝ)/4 ≤ 1/2).trans (fold_equations hf).2.2) (map_zero _) ?_
  simpa [SmoothGraph.base,Prod.norm_def] using hr

end FoldExit.Analytic
