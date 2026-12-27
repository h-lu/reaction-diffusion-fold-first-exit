module

public import Solution.Incoming.UniformPath

@[expose] public section

/-! # Changes in the slow source slope, also at height zero -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {n : ℕ}
    {v w : X} {b c σ M θ : ℝ} {z : Contact}

def rootDistance (g : Chart) (v w : X) := |g.low v-g.low w| + ‖v-w‖

def graphFactor (ip : IncomingParams p) := 5/4 + ip.rp.fc.fb.gp.C_v + 1

lemma graphFactor_pos (ip : IncomingParams p) : 0 < graphFactor ip := by
  have := ip.rp.fc.fb.gp.hC_v_pos
  unfold graphFactor
  positivity

lemma RootField.distance (h : RootField ip n v) (h' : RootField ip n w) :
    let g := buildChart ip.rp.fc n
    ‖((0:ℝ),g.lower v,v)-((0:ℝ),g.lower w,w)‖ ≤ graphFactor ip * rootDistance g v w := by
  intro g
  have hC := ip.rp.fc.fb.gp.hC_v_pos
  have hv : ‖g.U (g.low w) v-g.lower w‖ ≤ ip.rp.fc.fb.gp.C_v * ‖v-w‖ := by
    unfold Chart.lower Chart.U
    rw [add_sub_add_left_eq_sub]
    exact graphFluct_lipschitz_v _ _ n _ h.graph_radius h'.graph_radius
  have hu := (norm_sub_le_norm_sub_add_norm_sub (g.lower v) (g.U (g.low w) v)
    (g.lower w)).trans (add_le_add (chart_U_lip_mean ip n h.small _ _) hv)
  have h₁ := abs_nonneg (g.low v-g.low w)
  have h₂ := norm_nonneg (v-w)
  have h₃ := mul_nonneg hC.le h₁
  have h₄ := mul_nonneg hC.le h₂
  simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,graphFactor,rootDistance]
  rw [max_eq_right (le_max_of_le_right (norm_nonneg _))]
  exact max_le (by linarith only [hu,h₁,h₂,h₃]) (by linarith only [h₁,h₂,h₃,h₄])

def slopeFactor (A : OperatorWindow ip) :=
  A.Gbound * A.L + A.Gbound * graphFactor ip * (5/4)

lemma slopeFactor_pos (A : OperatorWindow ip) : 0 < slopeFactor A := by
  have := A.hG
  have := A.hL
  have := graphFactor_pos ip
  unfold slopeFactor
  positivity

lemma RootField.slope_gap (h : RootField ip n v) (h' : RootField ip n w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (A : OperatorWindow ip) :
    let g := buildChart ip.rp.fc n
    ‖sourceSlope p n g (g.low v,v) - sourceSlope p n g (g.low w,w)‖ ≤
      slopeFactor A * rootDistance g v w := by
  intro g
  let Y := deriv (fun s => g.U s v) (g.low v)
  let Z := deriv (fun s => g.U s w) (g.low w)
  let Gv := fderiv ℝ (fun x => jointSlow p n (0,x,v)) (g.lower v)
  let Gw := fderiv ℝ (fun x => jointSlow p n (0,x,w)) (g.lower w)
  have hv := (hc.2.2.2.2.2.2 _ h.lower.1 _ h.lower.2.1).1
  have hw := (hc.2.2.2.2.2.2 _ h'.lower.1 _ h'.lower.2.1).1
  rw [(sourceSlope_eq ip.rp.fc.fb.hL hv).2,(sourceSlope_eq ip.rp.fc.fb.hL hw).2]
  obtain ⟨_,_,_,hu,_⟩ := A.equilibrium n h.mean h'.mean h.small h'.small h.graph h'.graph
    h.lower.2.2.1 h'.lower.2.2.1
  have h₁ : ‖Gv Y - Gv Z‖ ≤ A.Gbound * (A.L * rootDistance g v w) := by
    rw [← map_sub]
    exact (Gv.le_opNorm _).trans (mul_le_mul (norm_partial_fast (A.slow n) h.graph h.small)
      hu (norm_nonneg _) A.hG.le)
  have h₂ : ‖Gv Z - Gw Z‖ ≤ A.Gbound * (graphFactor ip * rootDistance g v w) * (5/4) := by
    unfold Gv Gw
    rw [partial_fast (A.slow n) h.graph h.small,partial_fast (A.slow n) h'.graph h'.small,
      ← sub_apply]
    have hl := ((A.slow n).lip _ _ (joint_zero_mem h.graph h.small)
      (joint_zero_mem h'.graph h'.small)).trans (mul_le_mul_of_nonneg_left (h.distance h') A.hG.le)
    have hZ : ‖Z‖ ≤ 5/4 := norm_deriv_graphU_a_le' ip.rp.fc.fb.hL ip.rp.fc.fb.gp n _ h'.graph_radius
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hl ?_ (norm_nonneg _) ((norm_nonneg _).trans hl))
    simpa [Prod.norm_def] using hZ
  refine (norm_sub_le_norm_sub_add_norm_sub (Gv Y) (Gv Z) (Gw Z)).trans
    ((add_le_add h₁ h₂).trans_eq ?_)
  unfold slopeFactor
  ring

end FoldExit.Incoming
