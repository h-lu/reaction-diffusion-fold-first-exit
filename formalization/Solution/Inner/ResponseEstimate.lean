module

public import Solution.Inner.WindowRelaxation

public section

/-! # A uniform estimate for the fast response and its limiting readout -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp

lemma Actual.step_bound {u : X} (h : Actual ip n e u v V Y) (A : OperatorWindow ip) :
    |avg (reactionStep p n (buildChart ip.rp.fc n) e u v)| ≤ A.Fbound*max 1 Y := by
  let g := buildChart ip.rp.fc n
  have hp := h.param.1
  have hl := reaction_lip (A.fast n)
    (joint_mem (show |e| < ip.R_inc by rw [abs_of_pos hp]; exact h.param.2) h.fast h.slow)
    (joint_zero_mem h.graph h.slow)
  have hc : ‖(e,u,v)-((0:ℝ),g.U (avg u) v,v)‖ ≤ e*max 1 Y := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,sub_zero,
      Real.norm_eq_abs,abs_of_pos hp,max_eq_left (norm_nonneg _),mul_max_of_nonneg _ _ hp.le,mul_one]
    exact max_le_max le_rfl h.size
  refine (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0)
    (reactionStep p n g e u v) 0).trans ?_
  rw [reactionStep,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
  exact hl.trans ((mul_le_mul_of_nonneg_left hc A.hF.le).trans_eq (by ring))

lemma CloseFrame.read {u : X} (h : CloseFrame ip n z (critical (buildChart ip.rp.fc n) z)
    e u v V Y d) (U : SurfaceBounds ip.rp.fc K) (A : OperatorWindow ip)
    (hy : ‖normal (buildChart ip.rp.fc n) e u v-w‖ ≤ C) :
    let g := buildChart ip.rp.fc n
    |avg (reactionStep p n g e u v)-readout p n g z w| ≤ stepCost A K Y*d+A.Fbound*C := by
  intro g
  let y := normal g e u v
  let L := fderiv ℝ (fun b => F p n 0 b z.v) (resting g z)
  let B := F₁ p n (resting g z) z.v
  let f := reactionStep p n g e u v
  have hh := h.response U A
  dsimp only at hh
  rw [firstResponse_eq A h.frame.fast h.frame.slow] at hh
  have hf : ‖f-(B+L y)‖ ≤ stepCost A K Y*d := hh
  have hv : ‖L (y-w)‖ ≤ A.Fbound*C := A.fast_derivative n h.frame.fast h.frame.slow hy
  have hb : ‖f-(L w+B)‖ ≤ stepCost A K Y*d+A.Fbound*C := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (B+L y) _).trans (add_le_add hf ?_)
    rwa [add_comm (L w),add_sub_add_left_eq_sub,← map_sub]
  exact (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) (f-(L w+B)) 0).trans hb

end FoldExit.Inner
