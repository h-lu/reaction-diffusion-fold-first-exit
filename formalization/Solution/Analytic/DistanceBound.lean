module

public import Solution.Analytic.ClockResidual

public section

/-! # A uniform quadratic inequality for the displacement of the fold -/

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

lemma field_residual (hr : ‖z'.v-z.v-(z'.T-z.T) • z.V‖ ≤ R)
    (ht : |z'.T-z.T| ≤ T) (hv : ‖z.V‖ ≤ M) :
    ‖z'.v-z.v‖ ≤ R+T*M := by
  have hh := (norm_add_le _ _).trans (add_le_add hr
    (show ‖(z'.T-z.T) • z.V‖ ≤ T*M by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul ht hv (norm_nonneg _) ((abs_nonneg _).trans ht)))
  rwa [sub_add_cancel] at hh

lemma distance_le (ht : |z'.T-z.T| ≤ T) (hv : ‖z'.v-z.v‖ ≤ M)
    (ha : |critical (buildChart fc 0) z'-critical (buildChart fc n) z| ≤ A) :
    distanceAt fc n z z' ≤ max T (max A M) := by
  unfold distanceAt SmoothGraph.base
  rw [Prod.mk_sub_mk,Prod.norm_def,Real.norm_eq_abs]
  exact max_le_max ht (max_le_max ha hv)

lemma sum_scale (hL : 0 ≤ L) (hc : 0 ≤ C) (hε : 0 ≤ ε) (hr : R ≤ M*(ε+D^2)) :
    4*(L*ε+C*D^2+C*R) ≤ 4*(L+C+C*M)*(ε+D^2) := by
  linarith only [mul_le_mul_of_nonneg_left hr hc,mul_nonneg hL (sq_nonneg D),mul_nonneg hc hε]

lemma quadratic_distance (fc : FoldChartParams p) (hb : 0 < b) (hL : 0 < L) :
    ∃ K > (0:ℝ), ∀ {n : ℕ} {z z' : Contact} {ρ ε : ℝ}, 0 ≤ ε →
      FoldPoint fc n z → FoldPoint fc 0 z' → 3/8 ≤ ν p n (buildChart fc n) z →
      JetGap fc.fb.hL fc.fb.gp n z'.v z'.V (critical (buildChart fc 0) z') ρ (L*ε) →
      ‖z.V‖ ≤ 1+heatCost b →
      ‖z'.v-z.v-(z'.T-z.T) • z.V‖ ≤ (b+1)*ε+heatCost b^2*(z'.T-z.T)^2 →
      distanceAt fc n z z' ≤ K*(ε+(distanceAt fc n z z')^2) := by
  have hu : controlled fc.fb.gp (meanMap fc) 4 := extended_control _ _
  obtain ⟨J,hJ,h'⟩ := hu.vary_step
  obtain ⟨C,hC,h⟩ := hu
  have hc := zero_lt_one.trans_le hC
  have hj := zero_lt_one.trans_le hJ
  have hk := cost_pos hb
  let R := b+1+heatCost b^2
  let T := 4*(L+C+C*R)
  let M := R+T*(1+heatCost b)
  let A := 4*(L+J+J*M)
  refine ⟨max T (max A M),lt_of_lt_of_le (by unfold T R; positivity) (le_max_left _ _),?_⟩
  intro n z z' ρ ε hε hf hf' hn hg hv hr
  let D := distanceAt fc n z z'
  have he : (z'.T-z.T)^2 ≤ D^2 := sq_le_sq.mpr
    (le_trans (le_max_left _ _) (le_abs_self D))
  have hr' : ‖z'.v-z.v-(z'.T-z.T) • z.V‖ ≤ R*(ε+D^2) := by
    refine hr.trans ?_
    unfold R
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (heatCost b)),
      mul_nonneg (sq_nonneg (heatCost b)) hε,mul_nonneg (by positivity : 0 ≤ b+1) (sq_nonneg D)]
  have ht : |z'.T-z.T| ≤ T*(ε+D^2) :=
    (clock_residual hf hf' hn hg (h n) hr').trans (sum_scale hL.le hc.le hε le_rfl)
  have hy : ‖z'.v-z.v‖ ≤ M*(ε+D^2) :=
    (field_residual hr' ht hv).trans_eq (by unfold M; ring)
  have ha : |critical (buildChart fc 0) z'-critical (buildChart fc n) z| ≤ A*(ε+D^2) :=
    (mean_residual hf hf' hg (h' n) hy).trans (sum_scale hL.le hj.le hε le_rfl)
  rw [max_mul_of_nonneg _ _ (by positivity),max_mul_of_nonneg _ _ (by positivity)]
  exact distance_le ht hy ha

end FoldExit.Analytic
