module

public import Solution.Analytic.HeatRadius

public section

/-! # Weighted coefficients and full velocities at contact -/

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

lemma HeatPoint.field (h : HeatPoint p n b w z) (hb : 0 < b) :
    strip (heatRadius p b) (b+‖w‖) z.v := by
  intro t ht
  rw [h.value,map_add,boost_flat _ ht]
  refine (norm_add_le _ _).trans (add_le_add (by rw [Spectral.norm_flat]; exact h.hi)
    (le_trans (compare_norm ?_) (norm_proj_le n w)))
  intro j
  rw [boost_at,heat_apply p z.T h.pos.le,← mul_assoc,abs_mul,
    abs_of_pos (mul_pos (weight_pos _ _ _) (Real.exp_pos _))]
  refine mul_le_of_le_one_left (abs_nonneg _) ((heat_damp hb h.lo p t j).trans ?_)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mu_nonneg p _))
    (by positivity))

lemma HeatPoint.velocity (h : HeatPoint p n b w z) (hb : 0 < b) :
    strip (heatRadius p b) (1+heatCost b*‖w‖) z.V := by
  intro t ht
  have hc := cost_pos hb
  rw [show z.V = flat (-1) + (z.V-flat (-1)) by abel,
    map_add,boost_flat _ ht]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq (by rw [Spectral.norm_flat]; norm_num)) ?_)
  refine (coord_estimate hc.le ?_).trans (mul_le_mul_of_nonneg_left (norm_proj_le n w) hc.le)
  intro j
  rw [boost_at,h.speed,abs_mul,abs_of_pos (weight_pos _ _ _),abs_mul,abs_neg,
    abs_of_nonneg (mu_nonneg p _),abs_mul,abs_of_pos (Real.exp_pos _),← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [mul_comm _ (μ p j),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (heat_damp hb h.lo p t j)
    (mu_nonneg p _)).trans (single_heat hb _)

lemma HeatPoint.strips (h : HeatPoint p n b w z) (hb : 0 < b) (hw : ‖w‖ ≤ 1)
    (hs : b+‖w‖ ≤ D) :
    strip (heatRadius p b) D z.v ∧ strip (heatRadius p b) (1+heatCost b) z.V :=
  ⟨fun t ht => (h.field hb t ht).trans hs,fun t ht =>
    (h.velocity hb t ht).trans (add_le_add le_rfl (mul_le_of_le_one_right (cost_pos hb).le hw))⟩

end FoldExit.Analytic
