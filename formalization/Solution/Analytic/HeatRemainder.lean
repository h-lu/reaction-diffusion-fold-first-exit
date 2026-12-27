module

public import Solution.Analytic.HeatProjection

public section

/-! # Error at the true endpoints including the unresolved modes -/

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

lemma add_tail (ha : 0 ≤ A) (hr : 0 ≤ r) (hs : strip r A v)
    (hw : ‖proj n v-w-y‖ ≤ C) : ‖v-w-y‖ ≤ A*decay (r/8) n+C := by
  have he : v-w-y = high n v+(proj n v-w-y) := by unfold high; abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((hs.tail hr n).trans ?_) hw)
  rw [mul_comm A]
  exact mul_le_mul_of_nonneg_right (decay_mono (by linarith only [hr] : r/8 ≤ r) n) ha

theorem HeatPoint.remainders (h : HeatPoint p n b w z) (h' : HeatPoint p 0 b w z')
    (hL : 0 < p.L) (hb : 0 < b) (hw : ‖w‖ ≤ 1) :
    ‖z'.v-z.v-(z'.T-z.T) • z.V‖ ≤ (b+1)*decay (heatRadius p b/8) n +
      heatCost b^2*(z'.T-z.T)^2 ∧
    ‖z'.V-z.V‖ ≤ (1+heatCost b)*decay (heatRadius p b/8) n +
      heatCost b^2*|z'.T-z.T| := by
  have hr := (radius_pos hL hb).le
  have hc := cost_pos hb
  obtain ⟨hu,hv⟩ := h'.strips hb hw (add_le_add le_rfl hw)
  have hf := h.field_change (h'.cut n) hb hw
  have hg := h.speed_change (h'.cut n) hb hw
  simp only [Contact.v,Analytic.cut] at hf hg
  refine ⟨add_tail (n := n) (w := z.v) (y := (z'.T-z.T) • z.V)
    (C := heatCost b^2*(z'.T-z.T)^2) (by positivity) hr hu hf,?_⟩
  rw [← sub_zero (z'.V-z.V)]
  refine add_tail (n := n) (w := z.V) (y := 0) (C := heatCost b^2*|z'.T-z.T|)
    (by positivity) hr hv ?_
  rw [sub_zero]
  exact hg

end FoldExit.Analytic
