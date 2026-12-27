module

public import Solution.Inner.HistoryWeights

@[expose] public section

/-! # The source of the history equation at a larger weight -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {hL : 0 < p.L} {gp : GraphParams p} {n k : ℕ}
    {x y : ℝ × X} {α β B C : ℝ}

def weightedSource (hL : 0 < p.L) (gp : GraphParams p) (n k : ℕ) (β : ℝ)
    (q : ℝ × X) :=
  compHistP (weight gp k) β (histNonlin p gp n)
    (trajectory hL gp n (weight gp k) q,q)

lemma source_at (hL : 0 < p.L) (n k : ℕ) (hx : x ∈ histSet gp) (hb : 0 ≤ β)
    (t : Iic (0:ℝ)) :
    fieldAt β (weightedSource hL gp n k β) t x =
      histNonlin p gp n (fieldAt (weight gp k) (trajectory hL gp n (weight gp k)) t x,x) := by
  unfold fieldAt weightedSource
  rw [compHistP_histNonlin_eval gp n hb _ (hist_mem.mp hx),smul_smul,← Real.exp_add,
    neg_mul,neg_add_cancel,Real.exp_zero,one_smul]

lemma source_smooth (hL : 0 < p.L) (n : ℕ) (hk : k ≤ 5)
    (hx : x ∈ histSet gp) (hb : β ∈ Icc (tier gp k) gp.ηmax) :
    ContDiffAt ℝ k (weightedSource hL gp n k β) x := by
  have hu := trajectory_at hL n hk ⟨le_rfl,(weight_le gp k).trans (hb.1.trans hb.2)⟩ hx
  have hc := contDiffOn_compHistP k (hist_open gp)
    (convex_univ.prod (convex_ball 0 gp.R_g)) (scale_down (histNonlin_smooth gp n) hk)
    (weight_pos gp k) hb.1
  let W := trajectory hL gp n (weight gp k)
  have hj : ContDiffAt ℝ k (fun q => (W q,q)) x := hu.prodMk contDiffAt_id
  have hg : ContDiffAt ℝ k (compHistP (weight gp k) β (histNonlin p gp n)) (W x,x) :=
    hc.contDiffAt ((isOpen_univ.prod (hist_open gp)).mem_nhds ⟨trivial,hx⟩)
  unfold weightedSource
  exact hg.comp (f := fun q => (W q,q)) x hj

lemma nonlinear_direction (gp : GraphParams p) (n : ℕ) (hx : x ∈ histSet gp)
    (z d : ℝ × X) :
    ‖fderiv ℝ (histNonlin p gp n) (z,x) (d,0)‖ ≤ (2*gp.C₁*gp.R_g)*‖d‖ := by
  have hc := (nonlin_smooth gp n z hx).differentiableAt (by norm_num)
  have he := (hc.hasFDerivAt.comp (f := fun u => (u,x)) z
    ((hasFDerivAt_id z).prodMk (hasFDerivAt_const x z))).fderiv
  have hb := histNonlin_fderiv_z_le gp n z (hist_mem.mp hx)
  change ‖fderiv ℝ (histNonlin p gp n ∘ fun u => (u,x)) z‖ ≤ _ at hb
  rw [he] at hb
  exact ContinuousLinearMap.le_of_opNorm_le _ hb d

lemma weighted_eq (hL : 0 < p.L) (n : ℕ) (hx : x ∈ histSet gp)
    (hb : β ∈ Icc (tier gp k) gp.ηmax) :
    let hp := gp.hη₀_pos.trans_le ((base_le gp k).trans ((weight_le gp k).trans hb.1))
    let hμ : β < μ p 1 := by linarith only [hb.2,gp.hηmax_eq,mu_pos hL one_pos]
    trajectory hL gp n β x = lpInit p hL β hp n x +
      lpOp p hL β hp hμ (weightedSource hL gp n k β x) := by
  intro hp hμ
  have hw := (weight_le gp k).trans hb.1
  have ha := (base_le gp k).trans hw
  refine (histFix_eq hL gp n (hist_mem.mp hx) ⟨ha,hb.2⟩).trans ?_
  refine congrArg (lpInit p hL β hp n x + ·) (congrArg (lpOp p hL β hp hμ) ?_)
  apply BoundedContinuousFunction.ext
  intro t
  let w := histFix p hL gp n x (weight gp k)
  change compHistP β β (histNonlin p gp n) (histFix p hL gp n x β,x) t =
    compHistP (weight gp k) β (histNonlin p gp n) (w,x) t
  rw [compHistP_histNonlin_eval gp n hp.le _ (hist_mem.mp hx),
    compHistP_histNonlin_eval gp n hp.le _ (hist_mem.mp hx),
    ← histFix_compat hL gp n (hist_mem.mp hx) hw ⟨base_le gp k,hw.trans hb.2⟩ ⟨ha,hb.2⟩,
    histEmbed_apply,smul_smul,← Real.exp_add,
    show -β*t.val+(β-weight gp k)*t.val = -(weight gp k)*t.val by ring]

end FoldExit.Inner
