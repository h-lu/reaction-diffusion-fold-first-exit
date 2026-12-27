module

public import Solution.Incoming.RootExpansion

@[expose] public section

/-! # Bound on the slow derivative in the field variable at fixed fast mean -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {n : ℕ}
    {v w : X} {b c σ M θ s t d : ℝ} {z : Contact} {J : LagRates}

def sourceMap (p : Model) (n : ℕ) (g : Chart) (x : ℝ × X) :=
  source p n g x.1 x.2

def sourceFieldBound (ip : IncomingParams p) := ip.L_G_e * (ip.rp.fc.fb.gp.C_v + 1)

lemma sourceFieldBound_pos (ip : IncomingParams p) : 0 < sourceFieldBound ip :=
  mul_pos (one_pos.trans_le ip.hL_G_e_ge) (add_pos ip.rp.fc.fb.gp.hC_v_pos one_pos)

lemma RootField.source_field (h : RootField ip n v)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (V : X) :
    let g := buildChart ip.rp.fc n
    ‖fderiv ℝ (sourceMap p n g) (g.low v,v) (0,V)‖ ≤ sourceFieldBound ip * ‖V‖ := by
  intro g
  let a := g.low v
  have hi := (hc.2.2.2.2.2.2 _ h.lower.1 _ h.lower.2.1).1
  have hd : DifferentiableAt ℝ (sourceMap p n g) (a,v) :=
    (source_smooth ip.rp.fc.fb.hL hi).differentiableAt (by norm_num)
  have he : fderiv ℝ (source p n g a) v V = fderiv ℝ (sourceMap p n g) (a,v) (0,V) := by
    have hx := (hd.hasFDerivAt.comp v ((hasFDerivAt_const a v).prodMk (hasFDerivAt_id v))).fderiv
    exact congrArg (fun L : X →L[ℝ] X => L V) hx
  rw [← he]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_fderiv_le_of_lip' ℝ (sourceFieldBound_pos ip).le ?_) (norm_nonneg _))
  have hu : ContinuousAt (g.U a) v :=
    hi.2.2.2.2.1.continuousAt.comp (f := fun y => (a,y))
      (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [hu.norm.eventually (gt_mem_nhds h.graph),
    (continuous_norm.continuousAt (x := v)).eventually (gt_mem_nhds h.small),
    (continuous_norm.continuousAt (x := v)).eventually (gt_mem_nhds h.graph_radius)]
    with y hy hy' hy''
  have hl : ‖g.U a y-g.U a v‖ ≤ ip.rp.fc.fb.gp.C_v * ‖y-v‖ := by
    unfold Chart.U
    rw [add_sub_add_left_eq_sub]
    exact graphFluct_lipschitz_v _ _ n a hy'' h.graph_radius
  have hG := ip.hG_lip n 0 ⟨le_rfl,ip.he_safe_pos.le⟩ (g.U a y) y (g.U a v) v
    hy hy' h.graph h.small
  unfold sourceFieldBound
  rw [mul_assoc,add_mul,one_mul]
  have hp := mul_nonneg ip.rp.fc.fb.gp.hC_v_pos.le (norm_nonneg (y-v))
  exact hG.trans (mul_le_mul_of_nonneg_left (max_le (hl.trans (le_add_of_nonneg_right
    (norm_nonneg _))) (le_add_of_nonneg_left hp)) (zero_le_one.trans ip.hL_G_e_ge))

lemma RootField.source_split (h : RootField ip n v)
    (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (hh : 0 < (buildChart ip.rp.fc n).height v)
    {P : ℝ → X} (ht : P t = v) {V : X} (hv : HasDerivWithinAt P V (Iic t) t) :
    let g := buildChart ip.rp.fc n
    HasDerivWithinAt (fun y => slow p n g (P y))
      (fderiv ℝ g.low v V • sourceSlope p n g (g.low v,v) +
        fderiv ℝ (sourceMap p n g) (g.low v,v) (0,V)) (Iic t) t := by
  subst v
  intro g
  have hi := (hc.2.2.2.2.2.2 _ h.lower.1 _ h.lower.2.1).1
  have hs : DifferentiableAt ℝ (sourceMap p n g) (g.low (P t),P t) :=
    (source_smooth ip.rp.fc.fb.hL hi).differentiableAt (by norm_num)
  have hl := ((h.lower.2.2.2.2.2.2 hh).2.1.differentiableAt (by norm_num)).hasFDerivAt
  have hd := hs.hasFDerivAt.comp_hasDerivWithinAt t ((hl.comp_hasDerivWithinAt t hv).prodMk hv)
  have he : ∀ a : ℝ, (a,V) = a • ((1:ℝ),(0:X)) + ((0:ℝ),V) := by intro a; simp
  change HasDerivWithinAt _ (fderiv ℝ (sourceMap p n g) _
    (fderiv ℝ g.low (P t) V,V)) _ _ at hd
  rw [he,map_add,map_smul] at hd
  exact hd

end FoldExit.Incoming
