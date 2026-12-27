module

public import Solution.Transport.CommonBalance

public section

/-! # The small operator norm is retained on the fast direction -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Transport
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}

lemma Shadow.projection (q : Shadow ip e u v Y) (f g V : X) :
    ‖alongSurface (chart ip) (avg u) v f V - alongSurface (chart ip) (avg u) v g V‖ ≤
      9/4 * ‖f-g‖ := by
  rw [alongSurface_eq q.diff,alongSurface_eq q.diff,sub_sub_sub_cancel_right]
  let T := transOp p ip.rp.fc.fb.hL ip.rp.fc.fb.gp 0 (avg u) v
  have hT := norm_transOp_le ip.rp.fc.fb.hL ip.rp.fc.fb.gp 0 (avg u)
    (hist_mem.mp (domain_hist q.path))
  have hh := T.le_of_opNorm_le hT (f-g)
  rw [map_sub] at hh
  simp only [T,transOp,sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply] at hh
  exact hh

lemma Shadow.forcing_change (q : Shadow ip e u v Y) (q' : Shadow ip e u' v' Y)
    (S : SurfaceBounds ip.rp.fc K) (H : OperatorWindow ip)
    (hu : ‖u-u'‖ ≤ A) (hv : ‖v-v'‖ ≤ A) (hW : ‖W‖ ≤ Y) (hV : ‖V-W‖ ≤ C)
    (ht : ‖high n (F p 0 e u v)‖ ≤ M) :
    ‖forcing ip n e u v V - forcing ip 0 e u' v' W‖ ≤
      μ p 1/2 * ‖residual ip u v-residual ip u' v'‖ +
      (9/4 * (3*H.Fbound*(Y*e)*(K*A)+M) + (K*(e*C)+K*A*((H.Fbound+1)*(Y*e)))) := by
  have hc := (norm_nonneg _).trans hV
  have he := q.param.1
  have hy := zero_lt_one.trans_le q.one
  have hf := H.hF
  have hd := (S.pair 0 (hist_mem.mp (domain_hist q.path)) (hist_mem.mp (domain_hist q'.path))
    (base_dist hu hv)).2
  have hb := (S.point 0 (avg u) (hist_mem.mp (domain_hist q.path))).first (by decide)
  have hs : max ‖inc ip e u' v'‖ ‖e • W‖ ≤ (H.Fbound+1)*(Y*e) := by
    rw [add_mul,one_mul,norm_smul,Real.norm_eq_abs,abs_of_pos he]
    refine max_le ((q'.source H).trans (le_add_of_nonneg_right (by positivity))) ?_
    rw [mul_comm Y]
    exact (mul_le_mul_of_nonneg_left hW he.le).trans (le_add_of_nonneg_left (by positivity))
  have hg := alongSurface_change hb hd
    (show ‖inc ip e u' v'-inc ip e u' v'‖ ≤ 0 by simp)
    (show ‖e • V - e • W‖ ≤ e*C by
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos he]
      exact mul_le_mul_of_nonneg_left hV he.le) hs
  rw [zero_add,max_eq_right (by positivity)] at hg
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (alongSurface (chart ip) (avg u) v (inc ip e u' v') (e • V)) _).trans ?_
  rw [← add_assoc]
  refine add_le_add ((q.projection (force ip n e u v) (inc ip e u' v') (e • V)).trans ?_) hg
  rw [force_tail,sub_right_comm]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (q.reaction q' S H hu hv) ht)) (by norm_num : (0:ℝ) ≤ 9/4)).trans ?_
  linarith only [mul_nonneg (mu_nonneg p 1) (norm_nonneg (residual ip u v-residual ip u' v'))]

end FoldExit.Transport
