module

public import Solution.Inner.SurfaceChange

public section

/-! # First variation of the actual fast forcing relative to the graph -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {fc : FoldChartParams p} {ip : IncomingParams p} {n : ℕ}
    {g : Chart} {s t e a b K Y M C d : ℝ} {u v w y V W : X} {z : Contact} {r : Run}

lemma response_error (A : OperatorWindow ip) (he : e ∈ Ioo 0 ip.R_inc)
    (hu : ‖u‖ < ip.R_inc) (hv : ‖v‖ < ip.R_inc)
    (hg : ‖g.U (avg u) v‖ < ip.R_inc) (hy : ‖normal g e u v‖ ≤ Y) :
    ‖reactionStep p n g e u v - firstResponse p n (g.U (avg u) v) v (normal g e u v)‖ ≤
      A.Fbound * (max 1 Y)^2 * e := by
  let U := g.U (avg u) v
  let y := normal g e u v
  let step := reactionStep p n g e u v
  have h := reaction_remainder (A.fast n) A.hF.le
    (show |e| < ip.R_inc by rw [abs_of_pos he.1]; exact he.2) hu hg hv
  change ‖F p n e u v - F p n 0 U v - (fderiv ℝ (fun x => F p n 0 x v) U (u-U) +
    e • F₁ p n U v)‖ ≤ A.Fbound * (max |e| ‖u-U‖)^2 at h
  have hf : F p n e u v - F p n 0 U v = e • step :=
    (smul_inv_smul₀ he.1.ne' _).symm
  have hh : u - U = e • y := normal_eq he.1
  rw [hf,hh,map_smul,← smul_add,add_comm (fderiv ℝ (fun x => F p n 0 x v) U y),
    ← firstResponse_eq A hg hv,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos he.1] at h
  have hm : max e (e * ‖y‖) ≤ e * max 1 Y := by
    rw [mul_max_of_nonneg _ _ he.1.le,mul_one]
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_left hy he.1.le)
  apply le_of_mul_le_mul_left _ he.1
  exact h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_max_of_le_left he.1.le) hm 2) A.hF.le).trans_eq (by ring))

lemma response_change {u' v' : X} (A : OperatorWindow ip)
    (hu : ‖u‖ < ip.R_inc) (hv : ‖v‖ < ip.R_inc)
    (hu' : ‖u'‖ < ip.R_inc) (hv' : ‖v'‖ < ip.R_inc) (n : ℕ)
    (hy : ‖y‖ ≤ Y) (hd : max ‖u-u'‖ ‖v-v'‖ ≤ d) :
    ‖firstResponse p n u v y - firstResponse p n u' v' y‖ ≤
      A.Fbound*d*max 1 Y := by
  have h := (A.fast n).lip _ _ (joint_zero_mem hu hv) (joint_zero_mem hu' hv')
  have h₁ : ‖((0:ℝ),u,v) - (0,u',v')‖ ≤ d := by simpa [Prod.norm_def] using hd
  have h₂ := h.trans (mul_le_mul_of_nonneg_left h₁ A.hF.le)
  have ht : ‖((1:ℝ),y,(0:X))‖ ≤ max 1 Y := by
    simpa [Prod.norm_def] using max_le_max (le_refl (1:ℝ)) hy
  unfold firstResponse
  rw [← sub_apply]
  exact (ContinuousLinearMap.le_of_opNorm_le _ h₂ _).trans
    (mul_le_mul_of_nonneg_left ht ((norm_nonneg _).trans h₂))

end FoldExit.Inner
