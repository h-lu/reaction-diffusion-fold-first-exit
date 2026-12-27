module

public import Solution.Analytic.HeatScalar

@[expose] public section

/-! # Retained heat data at different times -/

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

def cut (n : ℕ) (z : Contact) : Contact := ⟨fun t => proj n (z.path t),z.T,proj n z.V⟩

lemma HeatPoint.cut (h : HeatPoint p 0 b w z) (n : ℕ) :
    HeatPoint p n b w (Analytic.cut n z) := by
  refine ⟨h.lo,h.pos,h.hi,?_,?_⟩
  · change proj n z.v = flat (b-z.T) + heat p z.T (proj n w)
    rw [h.value,proj_zero,← projCLM_eq_proj,map_add,projCLM_eq_proj,
      proj_flat,projCLM_eq_proj,heat_proj_comm _ _ h.pos.le]
  intro j
  change (proj n z.V-flat (-1)) j = -μ p j * proj n z.v j
  rw [show proj n z.V-flat (-1) = proj n (z.V-flat (-1)) by
    rw [← projCLM_eq_proj n (z.V-flat (-1)),map_sub,projCLM_eq_proj,
      projCLM_eq_proj,proj_flat],proj_apply,proj_apply,h.lap j]
  split <;> simp

lemma HeatPoint.speed_change (h : HeatPoint p n b w z) (h' : HeatPoint p n b w z')
    (hb : 0 < b) (hw : ‖w‖ ≤ 1) :
    ‖z'.V-z.V‖ ≤ heatCost b^2 * |z'.T-z.T| := by
  refine (coord_estimate (u := z'.V-z.V) (w := proj n w)
    (show 0 ≤ heatCost b^2*|z'.T-z.T| by positivity) ?_).trans
    (mul_le_of_le_one_right (by positivity) ((norm_proj_le _ _).trans hw))
  intro j
  rw [show z'.V-z.V = (z'.V-flat (-1))-(z.V-flat (-1)) by abel,lp.coeFn_sub,
    Pi.sub_apply,h'.speed,h.speed,← mul_sub,← sub_mul,abs_mul,abs_neg,
    abs_of_nonneg (mu_nonneg p _),abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (scalar_speed hb h'.lo h.lo (mu_nonneg p _)) (abs_nonneg _)

lemma HeatPoint.field_change (h : HeatPoint p n b w z) (h' : HeatPoint p n b w z')
    (hb : 0 < b) (hw : ‖w‖ ≤ 1) :
    ‖z'.v-z.v-(z'.T-z.T) • z.V‖ ≤ heatCost b^2 * (z'.T-z.T)^2 := by
  have he : flat (b-z'.T) = flat (b-z.T)+(z'.T-z.T) • flat (-1) := by
    rw [← flat_smul,← flat_add]
    congr 1
    ring
  have hh : z'.v-z.v-(z'.T-z.T) • z.V =
      heat p z'.T (proj n w)-heat p z.T (proj n w)-(z'.T-z.T) • (z.V-flat (-1)) := by
    rw [h'.value,h.value,he,smul_sub]
    abel
  rw [hh]
  refine (coord_estimate (w := proj n w)
    (show 0 ≤ heatCost b^2*(z'.T-z.T)^2 by positivity) ?_).trans
    (mul_le_of_le_one_right (by positivity) ((norm_proj_le _ _).trans hw))
  intro j
  rw [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_sub,Pi.sub_apply,heat_apply _ _ h'.pos.le,
    heat_apply _ _ h.pos.le,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,h.speed,
    ← mul_assoc (-μ p j),← mul_assoc,← sub_mul,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (scalar_field hb h'.lo h.lo (mu_nonneg p _)) (abs_nonneg _)

end FoldExit.Analytic
