module

public import Solution.Analytic.GraphStrip

public section

/-! # An error equation at equal mean with the full forcing tail as source -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
variable {p : Model} {n k j l : ℕ} {r t s a b c R M A C L K : ℝ} {u v w y : X}
variable {g : Chart} {gp : GraphParams p} {fc : FoldChartParams p} {B : Box}
  {α β D Y : ℝ} {f d : ℝ → X} {o : ℝ → ℝ}
variable {hL : 0 < p.L}
variable {δ m : ℝ}

lemma avg_norm (u v : X) : |avg u-avg v| ≤ ‖u-v‖ :=
  lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (u-v) 0

lemma arc_lip (gp : GraphParams p) (n : ℕ) (hv : ‖v‖ < gp.R_g)
    (hu : ‖u‖ ≤ gp.R_g) (hw : ‖w‖ ≤ gp.R_g) :
    ‖F p n 0 u v-F p n 0 w v‖ ≤ μ p 1/8*‖u-w‖ := by
  have he : F p n 0 u v-F p n 0 w v =
      cutoffNonlin p gp.R_g n (u,v)-cutoffNonlin p gp.R_g n (w,v) := by
    rw [gp.hcut_eq n u v hu hv,gp.hcut_eq n w v hw hv,add_sub_add_right_eq_sub]
  have hi : ∀ z : X, (z,v) ∈ (univ : Set X) ×ˢ Metric.ball (0 : X) gp.R_g :=
    fun _ => ⟨trivial,by simpa using hv⟩
  have hd (z : X) : DifferentiableAt ℝ (fun u' => cutoffNonlin p gp.R_g n (u',v)) z :=
    DifferentiableAt.comp (g := cutoffNonlin p gp.R_g n) (f := fun u' => (u',v)) z
      (((gp.hcut_smooth n).contDiffOn_one.differentiableOn one_ne_zero _ (hi z)).differentiableAt
        ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds (hi z)))
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const v z)).differentiableAt
  rw [he]
  exact (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z)
    (fun z _ => gp.hcut_Du n z v hv) (mem_univ w) (mem_univ u)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [gp.hDu_small]) (norm_nonneg _))

lemma Arc.difference (q : Arc hL gp v α β) (n : ℕ) (ha : a ∈ Icc α β) :
    ‖force hL gp 0 v a-force hL gp n v a‖ ≤
      μ p 1/8*‖U hL gp 0 v a-U hL gp n v a‖ + ‖high n (force hL gp 0 v a)‖ := by
  have ht (i : ℕ) : ‖U hL gp i v a‖ ≤ gp.R_g :=
    (norm_graphU_lt hL gp i (q.mean a ha) q.slow).le.trans (half_le_self gp.hR_pos.le)
  have hp : proj n (force hL gp 0 v a) = F p n 0 (U hL gp 0 v a) v := by
    unfold force F
    rw [proj_zero]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (proj n (force hL gp 0 v a)) _).trans ?_
  rw [add_comm]
  apply add_le_add _ le_rfl
  rw [hp]
  exact arc_lip gp n q.inside (ht 0) (ht n)

lemma adjust (hu : ‖u‖ ≤ 5/4) (hw : ‖v-w‖ ≤ μ p 1/8*‖y‖+C) :
    ‖(v-w)-(avg v-avg w) • u‖ ≤ μ p 1/2*‖y‖+3*C := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have hh := mul_le_mul (avg_norm v w) hu (norm_nonneg _) (norm_nonneg _)
  linarith only [hh,hw,norm_nonneg (v-w),mul_nonneg (mu_nonneg p 1) (norm_nonneg y)]

end FoldExit.Analytic
