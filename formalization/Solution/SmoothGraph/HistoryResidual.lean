module

public import Solution.SmoothGraph.PastRegularity

public section

/-! # Projection residuals in the weighted history norm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothGraph
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails MeasureTheory
variable {p : Model} {k i j n N l : ℕ} {d s t T C L A K M R e a η : ℝ}
    {w y v : X} {gp : GraphParams p}
open scoped BoundedContinuousFunction

lemma source_lipschitz {p : Model} (gp : GraphParams p) (n : ℕ)
    {η : ℝ} (hη0 : 0 ≤ η) (w₁ w₂ : Hist (ℝ × X)) {q : ℝ × X} (hq : ‖q.2‖ < gp.R_g) :
    ‖compHistP η η (histNonlin p gp n) (w₁, q) - compHistP η η (histNonlin p gp n) (w₂, q)‖ ≤
      (2 * gp.C₁ * gp.R_g) * ‖w₁ - w₂‖ := by
  have hL_nn : 0 ≤ 2 * gp.C₁ * gp.R_g := by have := gp.hC₁_pos; have := gp.hR_pos; positivity
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => ?_
  rw [FunLike.coe_sub, Pi.sub_apply,
    compHistP_histNonlin_eval gp n hη0 w₁ hq t, compHistP_histNonlin_eval gp n hη0 w₂ hq t,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (η * t.val) * _
      ≤ Real.exp (η * t.val) * ((2 * gp.C₁ * gp.R_g) *
          ‖Real.exp (-η * t.val) • w₁ t - Real.exp (-η * t.val) • w₂ t‖) :=
        mul_le_mul_of_nonneg_left (histNonlin_lip_z gp n hq) (Real.exp_pos _).le
    _ = (2 * gp.C₁ * gp.R_g) * ‖(w₁ - w₂) t‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have he1 : Real.exp (η * t.val) * Real.exp (-η * t.val) = 1 := by rw [← Real.exp_add]; simp
        calc _ = (Real.exp (η * t.val) * Real.exp (-η * t.val)) *
              ((2 * gp.C₁ * gp.R_g) * ‖w₁ t - w₂ t‖) := by ring
          _ = _ := by rw [he1, one_mul, FunLike.coe_sub, Pi.sub_apply]
    _ ≤ (2 * gp.C₁ * gp.R_g) * ‖w₁ - w₂‖ :=
        mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm (w₁ - w₂) t) hL_nn



lemma initial_residual (hL : 0 < p.L) (hη : 0 < η) (n : ℕ) (a : ℝ) (v : X) :
    ‖lpInit p hL η hη n (a,v) - lpInit p hL η hη 0 (a,v)‖ ≤ (μ p 1)⁻¹ * ‖high n v‖ := by
  have hm := mu_pos hL one_pos
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  rw [FunLike.coe_sub,Pi.sub_apply,lpInit_apply,lpInit_apply,Prod.norm_def,
    Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,proj_zero,← smul_sub,neg_sub_neg,← map_sub,
    norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hη.le (mem_Iic.mp t.property))
  refine max_le (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) he).trans ?_)
  exact ((invLapQ p hL).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_invLapQ_le hL) (norm_nonneg _))

lemma forcing_residual (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (a : ℝ)
    (hv : ‖v‖ < gp.R_g) (hc : 0 ≤ C)
    (h : ∀ t ≤ 0, ‖high n (cutoffNonlin p gp.R_g 0 (past p hL gp 0 a v t,v))‖ ≤ C) :
    let w := histFix p hL gp 0 (a,v) gp.ηmax
    ‖compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (w,(a,v)) -
      compHistP gp.ηmax gp.ηmax (histNonlin p gp 0) (w,(a,v))‖ ≤ C := by
  intro w
  have hη := gp.hη₀_pos.trans_le (hηmax_mem gp).1
  apply (BoundedContinuousFunction.norm_le hc).mpr
  intro t
  have ht : t.val ≤ 0 := t.property
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hη.le ht)
  rw [FunLike.coe_sub,Pi.sub_apply,compHistP_histNonlin_eval gp n hη.le w (q := (a,v)) hv,
    compHistP_histNonlin_eval gp 0 hη.le w (q := (a,v)) hv,← smul_sub,norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (mul_le_of_le_one_left (norm_nonneg _) he).trans
  rw [norm_sub_rev,Inner.hist_projection gp n,Function.comp_apply,projCLM_eq_proj]
  have hb := h t.val ht
  rw [past,min_eq_left ht,show clampNeg t.val = t from Subtype.ext (min_eq_left ht)] at hb
  exact hb

end FoldExit.SmoothGraph
