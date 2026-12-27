module

public import Solution.Inner.ActualPoint

@[expose] public section

/-! # Transporting the actual values to a point of the frozen graph -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {fc : FoldChartParams p} {ip : IncomingParams p} {n : ℕ}
    {g : Chart} {s t e a b K Y M C d : ℝ} {u v w y V W : X} {z : Contact} {r : Run}

structure CloseFrame (ip : IncomingParams p) (n : ℕ) (z : Contact)
    (b e : ℝ) (u v V : X) (Y d : ℝ) : Prop extends Actual ip n e u v V Y where
  frame : Frame ip n z b
  small : e ≤ d
  distance : ‖(avg u,v)-(b,z.v)‖ ≤ d
  diffusion : ‖(V-G p n e u v)-(z.V-FoldExit.slow p n (buildChart ip.rp.fc n) z.v)‖ ≤ d

lemma CloseFrame.pos (h : CloseFrame ip n z b e u v V Y d) : 0 < d :=
  h.param.1.trans_le h.small

lemma CloseFrame.slow_gap (h : CloseFrame ip n z b e u v V Y d) :
    ‖v-z.v‖ ≤ d := (le_max_right _ _).trans h.distance

lemma CloseFrame.changes (h : CloseFrame ip n z b e u v V Y d)
    (H : SurfaceBounds ip.rp.fc K) :
    let g := buildChart ip.rp.fc n
    max ‖g.U (avg u) v - g.U b z.v‖ ‖v-z.v‖ ≤ K*d ∧
    ‖fderiv ℝ (surface g) (avg u,v) - fderiv ℝ (surface g) (b,z.v)‖ ≤ K*d := by
  have hs := H.pair n (hist_mem.mp (domain_hist h.path))
    (hist_mem.mp (domain_hist h.frame.valid)) h.distance
  exact ⟨max_le hs.1 (h.slow_gap.trans (le_mul_of_one_le_left h.pos.le H.one)),hs.2⟩

lemma CloseFrame.total (h : CloseFrame ip n z b e u v V Y d)
    (H : SurfaceBounds ip.rp.fc K) :
    ‖(e,u,v)-((0:ℝ),(buildChart ip.rp.fc n).U b z.v,z.v)‖ ≤ (Y+K)*d := by
  have hK := H.one.trans (le_add_of_nonneg_left h.norm_pos)
  have hd := le_mul_of_one_le_left h.pos.le hK
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  refine max_le ?_ (max_le ?_ (h.slow_gap.trans hd))
  · rw [sub_zero,Real.norm_eq_abs,abs_of_pos h.param.1]
    exact h.small.trans hd
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((buildChart ip.rp.fc n).U (avg u) v) _).trans
    (add_le_add (h.size.trans ((mul_le_mul_of_nonneg_right h.small h.norm_pos).trans_eq
      (mul_comm _ _))) ((le_max_left _ _).trans (h.changes H).1))

lemma reaction_lip {f : JointDomain → X} {R : ℝ} {x y : JointDomain}
    (h : DerivativeBall f R K) (hx : ‖x‖ < R) (hy : ‖y‖ < R) :
    ‖f x - f y‖ ≤ K*‖x-y‖ := by
  have hc := convex_ball (0:JointDomain) R
  simp only [Metric.ball,dist_zero_right] at hc
  exact hc.norm_image_sub_le_of_norm_fderiv_le h.diff h.bound hy hx

lemma CloseFrame.slow_force (h : CloseFrame ip n z b e u v V Y d)
    (H : SurfaceBounds ip.rp.fc K) (A : OperatorWindow ip) :
    ‖G p n e u v - source p n (buildChart ip.rp.fc n) b z.v‖ ≤ A.Gbound*((Y+K)*d) := by
  have hs := joint_mem (show |e| < ip.R_inc by rw [abs_of_pos h.param.1]; exact h.param.2)
    h.fast h.slow
  exact (reaction_lip (A.slow n) hs (joint_zero_mem h.frame.fast h.frame.slow)).trans
    (mul_le_mul_of_nonneg_left (h.total H) A.hG.le)

end FoldExit.Inner
