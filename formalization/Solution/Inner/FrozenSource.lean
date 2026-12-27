module

public import Solution.Inner.SlowTrial
public import Solution.Inner.FrameDistance

@[expose] public section

/-! # Slow forcing at a frozen mean and its first expansion -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {fc : FoldChartParams p} {ip : IncomingParams p} {n : ℕ}
    {g : Chart} {s t e a b K Y M C d : ℝ} {u v w y V W : X} {z : Contact} {r : Run}

def sourceCost (A : OperatorWindow ip) (L : ℝ) := A.Gbound*((5/4)^2+L)

lemma frozen_source {D : LagBall ip} {c σ L : ℝ} {B : Box}
    (h : ReducedWindow ip D n a c σ z w) (A : OperatorWindow ip)
    (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (hr : GraphRemainder ip L) (q : Frame ip n z b) :
    let g := buildChart ip.rp.fc n
    let x := b-critical g z
    ‖source p n g b z.v - slow p n g z.v - x • psi p n g z‖ ≤ sourceCost A L * x^2 := by
  intro g x
  let U := g.U b z.v
  let W := g.lower z.v
  let F := fderiv ℝ (fun y => G p n 0 y z.v) W
  let D₁ := deriv (fun y => g.U y z.v) (g.low z.v)
  have hf : RootField ip n z.v := h.field z.T (right_mem_Icc.mpr h.red.1.le)
  have he : psi p n g z = F D₁ := (h.contact_slope hc).symm.trans
    (sourceSlope_eq ip.rp.fc.fb.hL (h.invariance hc _ (right_mem_Icc.mpr h.red.1.le))).2
  have ht := reaction_remainder (A.slow n) A.hG.le
    (show |(0:ℝ)| < ip.R_inc by rw [abs_zero]; exact ip.hR_inc_pos) q.fast hf.graph hf.small
  simp only [abs_zero,zero_smul,add_zero,max_eq_right (norm_nonneg _),jointSlow] at ht
  have h₁ : ‖U-W‖ ≤ 5/4*|x| := by
    unfold x
    rw [← h.contact_low]
    exact chart_U_lip_mean ip n hf.small _ _
  have h₂ : ‖U-W-x • D₁‖ ≤ L*|x|^2 := by
    unfold x
    rw [← h.contact_low]
    exact hr.bound hf b
  have h₃ := A.slow_derivative n hf.graph hf.small h₂
  change ‖F _‖ ≤ _ at h₃
  rw [he,← map_smul,show source p n g b z.v - slow p n g z.v - F (x • D₁) =
    (G p n 0 U z.v - G p n 0 W z.v - F (U-W)) + F (U-W-x • D₁) by
      rw [map_sub F (U-W) (x • D₁)]; unfold source slow U W; abel]
  refine (norm_add_le _ _).trans ((add_le_add (ht.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) A.hG.le)) h₃).trans_eq ?_)
  rw [mul_pow,sq_abs]
  unfold sourceCost
  ring

lemma Actual.freeze (h : Actual ip n e u v V Y) (q : Frame ip n z (avg u))
    (H : SurfaceBounds ip.rp.fc K) (A : OperatorWindow ip) :
    ‖G p n e u v - source p n (buildChart ip.rp.fc n) (avg u) z.v‖ ≤
      A.Gbound*(e*(1+Y) + K*‖v-z.v‖) := by
  let g := buildChart ip.rp.fc n
  have hg := (H.pair n (a := avg u) (b := avg u) (hist_mem.mp (domain_hist h.path))
    (hist_mem.mp (domain_hist q.valid)) (d := ‖v-z.v‖) (by simp [Prod.norm_def])).1
  have hp := h.param.1
  have hk := le_mul_of_one_le_left (norm_nonneg (v-z.v)) H.one
  have hy := h.norm_pos
  have he := le_mul_of_one_le_right hp.le (le_add_of_nonneg_right hy)
  refine (reaction_lip (A.slow n) (joint_mem
    (show |e| < ip.R_inc by rw [abs_of_pos hp]; exact h.param.2) h.fast h.slow)
    (joint_zero_mem q.fast q.slow)).trans (mul_le_mul_of_nonneg_left ?_ A.hG.le)
  simp only [Prod.mk_sub_mk,Prod.norm_def,sub_zero,Real.norm_eq_abs,abs_of_pos hp]
  exact max_le (he.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hk)))
    (max_le ((norm_sub_le_norm_sub_add_norm_sub _ (g.U (avg u) v) _).trans
      (add_le_add (h.size.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) hp.le)) hg)) (hk.trans (le_add_of_nonneg_left
          (by positivity))))

end FoldExit.Inner
