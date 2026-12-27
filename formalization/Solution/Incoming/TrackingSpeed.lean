/-
  Solution/Incoming/TrackingSpeed.lean
  Rank-uniform root-speed asymptotics (eq. 4.18) and `speed` quadratic Taylor remainder
  along the attracting branch for Section 4.2 of the fold first-exit formalization.
-/
module

public import Solution.Incoming.TrackingRoot

public section

open scoped Topology ContDiff BoundedContinuousFunction
open Set Filter MeasureTheory

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

/-! ### 1. Lipschitz bound on `chart.height` and rank-uniform `C^{1,1}` bound in `a` -/

lemma height_lip {p : Model} (fc : FoldChartParams p) (n : ℕ) {v₁ v₂ : X}
    (h₁ : ‖Q v₁‖ < fc.Z_c) (h₂ : ‖Q v₂‖ < fc.Z_c) :
    let g := buildChart fc n
    |g.height v₁ - g.height v₂| ≤ (1 + 2 * fc.fb.C_z) * ‖v₁ - v₂‖ := by
  intro g
  have h1 : |avg v₁ - avg v₂| ≤ ‖v₁ - v₂‖ := by
    have := lp.norm_apply_le_norm (by simp) (v₁ - v₂) 0
    simpa [avg] using this
  have h2 : |g.hgt (g.fold (Q v₁)) (Q v₁) - g.hgt (g.fold (Q v₂)) (Q v₂)| ≤
      2 * fc.fb.C_z * ‖Q v₁ - Q v₂‖ := hgt_min_lipschitz fc n h₁ h₂
  have hQ : ‖Q v₁ - Q v₂‖ ≤ ‖v₁ - v₂‖ := by
    rw [← QCLM_eq_Q, ← QCLM_eq_Q, ← map_sub, QCLM_eq_Q]; exact norm_Q_le _
  have h2' : |g.hgt (g.fold (Q v₁)) (Q v₁) - g.hgt (g.fold (Q v₂)) (Q v₂)| ≤
      2 * fc.fb.C_z * ‖v₁ - v₂‖ :=
    h2.trans (mul_le_mul_of_nonneg_left hQ (by have := fc.fb.hC_z_pos; positivity))
  have hrew : g.height v₁ - g.height v₂ =
      (avg v₁ - avg v₂) - (g.hgt (g.fold (Q v₁)) (Q v₁) - g.hgt (g.fold (Q v₂)) (Q v₂)) := by
    dsimp only [Chart.height]; ring
  rw [hrew]; exact (abs_sub _ _).trans (by linarith only [h1, h2'])

private lemma norm_histFix_sub_a_eta {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {η : ℝ} (hη : η ∈ Icc gp.η₀ gp.ηmax) (a₁ a₂ : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    ‖histFix p hL gp n (a₁, v) η - histFix p hL gp n (a₂, v) η‖ ≤ 2 * |a₁ - a₂| := by
  have hη0 : 0 < η := lt_of_lt_of_le gp.hη₀_pos hη.1
  have hη1 : η < μ p 1 := by linarith [hη.2, gp.hηmax_eq, mu_pos hL one_pos]
  have h1 := histFix_eq hL gp n (q := (a₁, v)) hv hη
  have h2 := histFix_eq hL gp n (q := (a₂, v)) hv hη
  have hN_eq : compHistP η η (histNonlin p gp n) (histFix p hL gp n (a₂, v) η, (a₂, v)) =
      compHistP η η (histNonlin p gp n) (histFix p hL gp n (a₂, v) η, (a₁, v)) := by
    refine BoundedContinuousFunction.ext fun t => ?_
    change compHistP η η (histNonlin p gp n) (histFix p hL gp n (a₂, v) η, (a₂, v)) t =
      compHistP η η (histNonlin p gp n) (histFix p hL gp n (a₂, v) η, (a₁, v)) t
    rw [compHistP_histNonlin_eval gp n hη0.le (q := (a₂, v)) _ hv t,
      compHistP_histNonlin_eval gp n hη0.le (q := (a₁, v)) _ hv t]
    rfl
  rw [hN_eq] at h2
  have hdiff_eq : histFix p hL gp n (a₁, v) η - histFix p hL gp n (a₂, v) η =
      lpInit p hL η hη0 n (a₁ - a₂, 0) +
      lpOp p hL η hη0 hη1
        (compHistP η η (histNonlin p gp n) (histFix p hL gp n (a₁, v) η, (a₁, v)) -
         compHistP η η (histNonlin p gp n) (histFix p hL gp n (a₂, v) η, (a₁, v))) := by
    have hsub : ((a₁ - a₂, (0 : X)) : ℝ × X) = (a₁, v) - (a₂, v) := Prod.ext rfl (sub_self v).symm
    rw [hsub, map_sub, map_sub]
    calc _ = (lpInit p hL η hη0 n (a₁, v) +
            lpOp p hL η hη0 hη1 (compHistP η η (histNonlin p gp n) (histFix p hL gp n (a₁, v) η, (a₁, v)))) -
          (lpInit p hL η hη0 n (a₂, v) +
            lpOp p hL η hη0 hη1 (compHistP η η (histNonlin p gp n) (histFix p hL gp n (a₂, v) η, (a₁, v)))) :=
          congrArg₂ (· - ·) h1 h2
      _ = _ := by abel
  have hinit_bd : ‖lpInit p hL η hη0 n (a₁ - a₂, 0)‖ ≤ |a₁ - a₂| := by
    refine (BoundedContinuousFunction.norm_le (abs_nonneg _)).mpr fun t => ?_
    rw [lpInit_apply, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs, show avg (0 : X) = 0 by simp [avg], mul_zero, sub_zero, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hη0.le t.property)) (abs_nonneg _)).trans_eq (one_mul _)
    · rw [show proj n (0 : X) = 0 by ext j; simp [proj_apply], map_zero, neg_zero, smul_zero, norm_zero]
      exact abs_nonneg _
  have hlip_bd : ‖compHistP η η (histNonlin p gp n) (histFix p hL gp n (a₁, v) η, (a₁, v)) -
      compHistP η η (histNonlin p gp n) (histFix p hL gp n (a₂, v) η, (a₁, v))‖ ≤
      (2 * gp.C₁ * gp.R_g) * ‖histFix p hL gp n (a₁, v) η - histFix p hL gp n (a₂, v) η‖ := by
    refine (BoundedContinuousFunction.norm_le (by have := gp.hC₁_pos; have := gp.hR_pos; positivity)).mpr fun t => ?_
    change ‖compHistP η η (histNonlin p gp n) (histFix p hL gp n (a₁, v) η, (a₁, v)) t -
      compHistP η η (histNonlin p gp n) (histFix p hL gp n (a₂, v) η, (a₁, v)) t‖ ≤ _
    rw [compHistP_histNonlin_eval gp n hη0.le (q := (a₁, v)) _ hv t,
      compHistP_histNonlin_eval gp n hη0.le (q := (a₁, v)) _ hv t,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ Real.exp (η * t.val) * ((2 * gp.C₁ * gp.R_g) *
            ‖Real.exp (-η * t.val) • (histFix p hL gp n (a₁, v) η t - histFix p hL gp n (a₂, v) η t)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [smul_sub]; exact histNonlin_lip_z gp n hv
      _ = (2 * gp.C₁ * gp.R_g) * ‖histFix p hL gp n (a₁, v) η t - histFix p hL gp n (a₂, v) η t‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hc : Real.exp (η * t.val) * Real.exp (-η * t.val) = 1 := by
            rw [← Real.exp_add, show η * t.val + -η * t.val = 0 by ring, Real.exp_zero]
          calc _ = (Real.exp (η * t.val) * Real.exp (-η * t.val)) *
                  ((2 * gp.C₁ * gp.R_g) * ‖histFix p hL gp n (a₁, v) η t - histFix p hL gp n (a₂, v) η t‖) := by ring
            _ = _ := by rw [hc, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (BoundedContinuousFunction.norm_coe_le_norm (histFix p hL gp n (a₁, v) η - histFix p hL gp n (a₂, v) η) t)
          (by have := gp.hC₁_pos; have := gp.hR_pos; positivity)
  have hK_le : ‖lpOp p hL η hη0 hη1‖ ≤ max gp.η₀⁻¹ (μ p 1 - gp.ηmax)⁻¹ :=
    (norm_lpOp_le hL hη0 hη1).trans (max_le_max (inv_anti₀ gp.hη₀_pos hη.1)
      (inv_anti₀ (by rw [gp.hηmax_eq]; linarith only [mu_pos hL one_pos]) (by linarith only [hη.2])))
  have hK_bd := ((lpOp p hL η hη0 hη1).le_opNorm _).trans
    (mul_le_mul hK_le hlip_bd (norm_nonneg _)
      (le_max_of_le_left (inv_nonneg.mpr gp.hη₀_pos.le)))
  have hhalf := mul_le_mul_of_nonneg_right gp.hK_small
    (norm_nonneg (histFix p hL gp n (a₁, v) η - histFix p hL gp n (a₂, v) η))
  have htri : ‖histFix p hL gp n (a₁, v) η - histFix p hL gp n (a₂, v) η‖ ≤
      ‖lpInit p hL η hη0 n (a₁ - a₂, 0)‖ +
      ‖lpOp p hL η hη0 hη1 (compHistP η η (histNonlin p gp n) (histFix p hL gp n (a₁, v) η, (a₁, v)) -
         compHistP η η (histNonlin p gp n) (histFix p hL gp n (a₂, v) η, (a₁, v)))‖ :=
    hdiff_eq ▸ norm_add_le _ _
  linarith only [htri, hinit_bd, hK_bd, hhalf]

private lemma histNonlin_Dz_lip {p : Model} (gp : GraphParams p) {M₂_cut : ℝ} (hM₂ : 0 ≤ M₂_cut)
    (hD2_0 : ∀ z ∈ univ ×ˢ Metric.ball (0 : X) gp.R_g,
      ‖fderiv ℝ (fderiv ℝ (cutoffNonlin p gp.R_g 0)) z‖ ≤ M₂_cut)
    (n : ℕ) {v : X} (hv : ‖v‖ < gp.R_g) (z₁ z₂ : ℝ × X) :
    ‖fderiv ℝ (fun z' => cutoffNonlin p gp.R_g n (combCLM z', v)) z₁ -
     fderiv ℝ (fun z' => cutoffNonlin p gp.R_g n (combCLM z', v)) z₂‖ ≤ 4 * M₂_cut * ‖z₁ - z₂‖ := by
  let f₀ : X → X := fun u => cutoffNonlin p gp.R_g 0 (u, v)
  let fn : X → X := fun u => cutoffNonlin p gp.R_g n (u, v)
  have hfn_eq : fn = (projCLM n) ∘ f₀ := funext fun u => by
    dsimp only [fn, f₀, Function.comp_apply, cutoffNonlin]
    rw [proj_zero, ← projCLM_eq_proj, map_smul, projCLM_eq_proj]
  have hD2_u : ∀ u : X, ‖fderiv ℝ (fderiv ℝ f₀) u‖ ≤ M₂_cut := fun u => by
    have hmem : (u, v) ∈ univ ×ˢ Metric.ball (0 : X) gp.R_g :=
      ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩
    have hsm := (gp.hcut_smooth 0).2.2.2.2
    have hcd1 : ∀ u' : X, DifferentiableAt ℝ (cutoffNonlin p gp.R_g 0) (u', v) := fun u' =>
      ((gp.hcut_smooth 0).contDiffOn_one.differentiableOn one_ne_zero (u', v)
        ⟨trivial, hmem.2⟩).differentiableAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, hmem.2⟩)
    have hfeq : fderiv ℝ f₀ = fun u' =>
        (fderiv ℝ (cutoffNonlin p gp.R_g 0) (u', v)).comp (ContinuousLinearMap.inl ℝ X X) :=
      funext fun u' => ((hcd1 u').hasFDerivAt.comp (g := cutoffNonlin p gp.R_g 0)
        (f := fun y : X => (y, v)) u' ((hasFDerivAt_id u').prodMk (hasFDerivAt_const v u'))).fderiv
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (cutoffNonlin p gp.R_g 0)) (u, v) :=
      (hsm.contDiffOn_one.differentiableOn one_ne_zero (u, v) hmem).differentiableAt
        ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hmem)
    let post : ((X × X) →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
      (ContinuousLinearMap.compL ℝ X (X × X) X).flip (ContinuousLinearMap.inl ℝ X X)
    have hfd : fderiv ℝ (fderiv ℝ f₀) u =
        post.comp ((fderiv ℝ (fderiv ℝ (cutoffNonlin p gp.R_g 0)) (u, v)).comp (ContinuousLinearMap.inl ℝ X X)) := by
      rw [hfeq]; exact (post.hasFDerivAt.comp u (hd2.hasFDerivAt.comp (f := fun y : X => (y, v)) u
        ((hasFDerivAt_id u).prodMk (hasFDerivAt_const v u)))).fderiv
    rw [hfd]
    have hnp : ‖post‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
      rw [one_mul]; change ‖T.comp (ContinuousLinearMap.inl ℝ X X)‖ ≤ ‖T‖
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
          simp [Prod.norm_def]) (norm_nonneg _)).trans_eq (mul_one _))
    have hni : ‖ContinuousLinearMap.inl ℝ X X‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Prod.norm_def]
    calc _ ≤ ‖post‖ * (‖fderiv ℝ (fderiv ℝ (cutoffNonlin p gp.R_g 0)) (u, v)‖ * ‖ContinuousLinearMap.inl ℝ X X‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (M₂_cut * 1) := mul_le_mul hnp (mul_le_mul (hD2_0 (u, v) hmem) hni (norm_nonneg _) hM₂) (by positivity) zero_le_one
      _ = M₂_cut := by ring
  have hd_f0' : ∀ u : X, DifferentiableAt ℝ (fderiv ℝ f₀) u := fun u => by
    have hmem : (u, v) ∈ univ ×ˢ Metric.ball (0 : X) gp.R_g :=
      ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩
    have hcd1 : ∀ u' : X, DifferentiableAt ℝ (cutoffNonlin p gp.R_g 0) (u', v) := fun u' =>
      ((gp.hcut_smooth 0).contDiffOn_one.differentiableOn one_ne_zero (u', v) ⟨trivial, hmem.2⟩).differentiableAt
        ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, hmem.2⟩)
    have hfeq : fderiv ℝ f₀ = fun u' =>
        (fderiv ℝ (cutoffNonlin p gp.R_g 0) (u', v)).comp (ContinuousLinearMap.inl ℝ X X) :=
      funext fun u' => ((hcd1 u').hasFDerivAt.comp (g := cutoffNonlin p gp.R_g 0)
        (f := fun y : X => (y, v)) u' ((hasFDerivAt_id u').prodMk (hasFDerivAt_const v u'))).fderiv
    let post : ((X × X) →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
      (ContinuousLinearMap.compL ℝ X (X × X) X).flip (ContinuousLinearMap.inl ℝ X X)
    have hd2 := ((gp.hcut_smooth 0).2.2.2.2.contDiffOn_one.differentiableOn one_ne_zero (u, v) hmem).differentiableAt
      ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hmem)
    rw [hfeq]
    exact (post.hasFDerivAt.comp u (hd2.hasFDerivAt.comp (f := fun y : X => (y, v)) u
      ((hasFDerivAt_id u).prodMk (hasFDerivAt_const v u)))).differentiableAt
  have hd_f0 : ∀ u : X, DifferentiableAt ℝ f₀ u := fun u =>
    DifferentiableAt.comp (g := cutoffNonlin p gp.R_g 0) (f := fun u' => (u', v)) u
      (((gp.hcut_smooth 0).contDiffOn_one.differentiableOn one_ne_zero (u, v)
        ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩).differentiableAt
        ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
          ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩))
      ((hasFDerivAt_id u).prodMk (hasFDerivAt_const v u)).differentiableAt
  have hfz_eq : ∀ z : ℝ × X, fderiv ℝ (fun z' => cutoffNonlin p gp.R_g n (combCLM z', v)) z =
      ((projCLM n).comp (fderiv ℝ f₀ (combCLM z))).comp combCLM := fun z => by
    have hcomp : (fun z' : ℝ × X => cutoffNonlin p gp.R_g n (combCLM z', v)) = (projCLM n ∘ f₀) ∘ combCLM :=
      funext fun z' => by change fn (combCLM z') = _; rw [hfn_eq]; rfl
    rw [hcomp]
    exact (((projCLM n).hasFDerivAt.comp (combCLM z) (hd_f0 (combCLM z)).hasFDerivAt).comp z combCLM.hasFDerivAt).fderiv
  rw [hfz_eq z₁, hfz_eq z₂]
  have hnp : ‖projCLM n‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul, projCLM_eq_proj]; exact norm_proj_le n w
  have hsub_eq : ((projCLM n).comp (fderiv ℝ f₀ (combCLM z₁))).comp combCLM -
      ((projCLM n).comp (fderiv ℝ f₀ (combCLM z₂))).comp combCLM =
      ((projCLM n).comp (fderiv ℝ f₀ (combCLM z₁) - fderiv ℝ f₀ (combCLM z₂))).comp combCLM :=
    ContinuousLinearMap.ext fun y => by simp
  rw [hsub_eq]
  have hdiff := norm_fderiv_diff_le_of_second_bound convex_univ hM₂ (fun u _ => hd_f0' u)
    (fun u _ => hD2_u u) (mem_univ (combCLM z₂)) (mem_univ (combCLM z₁))
  calc _ ≤ (‖projCLM n‖ * ‖fderiv ℝ f₀ (combCLM z₁) - fderiv ℝ f₀ (combCLM z₂)‖) * ‖combCLM‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ (1 * (M₂_cut * ‖combCLM (z₁ - z₂)‖)) * 2 :=
        mul_le_mul (mul_le_mul hnp (by simpa [map_sub] using hdiff) (norm_nonneg _) zero_le_one)
          norm_combCLM_le (norm_nonneg _) (by positivity)
    _ ≤ (1 * (M₂_cut * (2 * ‖z₁ - z₂‖))) * 2 := by
        gcongr; exact (combCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_right norm_combCLM_le (norm_nonneg _))
    _ = 4 * M₂_cut * ‖z₁ - z₂‖ := by ring

private lemma histFix_contDiffOn_eta1 {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) :
    let η₁ := gp.ηmax / 2
    ContDiffOn ℝ 1 (fun q : ℝ × X => histFix p hL gp n q η₁) (univ ×ˢ Metric.ball (0 : X) gp.R_g) := by
  intro η₁
  have hη1_pos : 0 < η₁ := by dsimp only [η₁]; rw [gp.hηmax_eq]; have := mu_pos hL one_pos; positivity
  have hη1_le : η₁ ≤ gp.ηmax := by have h := hη1_pos; dsimp only [η₁] at h ⊢; linarith only [h]
  have hη1_ge_nl : (nlWeight 1 : ℝ) * gp.η₀ ≤ η₁ := by
    have hw : 2 * nlWeight 1 ≤ nlWeight 5 := by decide
    have hwr : (2 : ℝ) * (nlWeight 1 : ℝ) ≤ (nlWeight 5 : ℝ) := by exact_mod_cast hw
    dsimp only [η₁]; nlinarith only [gp.hη_range, gp.hη₀_pos, hwr]
  let K : ∀ η, Hist X →L[ℝ] Hist (ℝ × X) := fun η =>
    if h : η ∈ Icc gp.η₀ gp.ηmax then
      lpOp p hL η (lt_of_lt_of_le gp.hη₀_pos h.1) (by linarith [h.2, gp.hηmax_eq, mu_pos hL one_pos])
    else 0
  let L₀ : (ℝ × X) → ∀ η, Hist (ℝ × X) := fun q η =>
    if h : η ∈ Icc gp.η₀ gp.ηmax then lpInit p hL η (lt_of_lt_of_le gp.hη₀_pos h.1) n q else 0
  have hsm1 : ScaleSmoothOn 1 (univ ×ˢ (univ ×ˢ Metric.ball (0 : X) gp.R_g)) (histNonlin p gp n) :=
    (histNonlin_smooth gp n).of_succ.of_succ.of_succ.of_succ
  exact contDiffOn_nonlinear_scale_fix 1 (isOpen_univ.prod Metric.isOpen_ball)
    (convex_univ.prod (convex_ball 0 gp.R_g)) hsm1
    (by have := gp.hC₁_pos; have := gp.hR_pos; positivity)
    (fun z q hq => histNonlin_fderiv_z_le gp n z (by simpa [Metric.mem_ball, dist_zero_right] using hq.2))
    gp.hη₀_pos.le gp.hη₀_pos le_rfl K
    (fun η hη => by
      simp only [K, hη, ↓reduceDIte]
      exact (mul_le_mul_of_nonneg_right (lp_norm_K_le hL gp hη)
        (by have := gp.hC₁_pos; have := gp.hR_pos; positivity)).trans gp.hK_small)
    (fun α β h hα hβ => by simp only [K, hα, hβ, ↓reduceDIte]; exact lpOp_compat hL h _ _ _ _)
    L₀
    (fun q _ α β h hα hβ => by simp only [L₀, hα, hβ, ↓reduceDIte]; exact lpInit_compat hL h _ _ n q)
    (fun η hη => by
      simp only [L₀, hη, ↓reduceDIte]
      exact ((lpInit p hL η (lt_of_lt_of_le gp.hη₀_pos hη.1) n).contDiff.of_le le_top).contDiffOn)
    (histFix p hL gp n)
    (fun q hq η hη => by
      simp only [K, L₀, hη, ↓reduceDIte]
      exact histFix_eq hL gp n (by simpa [Metric.mem_ball, dist_zero_right] using hq.2) hη)
    η₁ ⟨hη1_ge_nl, hη1_le⟩

private lemma histFix_deriv_src_eval {p : Model} (_hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {η₁ : ℝ} (hη1_pos : 0 < η₁) (hη1_le : η₁ ≤ gp.ηmax)
    {v : X} (hv : ‖v‖ < gp.R_g)
    {w₁ w₂ : ℝ → Hist (ℝ × X)} {src : ℝ → Hist X}
    (hw1_diff : ∀ a : ℝ, DifferentiableAt ℝ w₁ a)
    (hdw2_eq_emb : ∀ a : ℝ, HasDerivAt w₂ (histEmbed (ℝ × X) hη1_le (deriv w₁ a)) a)
    (hsrc_def : ∀ b : ℝ, src b = compHistP η₁ gp.ηmax (histNonlin p gp n) (w₁ b, (b, v)))
    (hsrc_cd : ∀ a : ℝ, DifferentiableAt ℝ src a)
    (a : ℝ) (t : Iic (0 : ℝ)) :
    deriv src a t = (fderiv ℝ (fun z' => cutoffNonlin p gp.R_g n (combCLM z', v))
      (Real.exp (-η₁ * t.val) • w₁ a t)) (deriv w₂ a t) := by
  have hηm_pos : 0 < gp.ηmax := lt_of_lt_of_le hη1_pos hη1_le
  let ev : Hist X →L[ℝ] X := BoundedContinuousFunction.evalCLM ℝ t
  have h1 : HasDerivAt (fun b => src b t) (deriv src a t) a :=
    ev.hasFDerivAt.comp_hasDerivAt a (hsrc_cd a).hasDerivAt
  let fz : ℝ × X → X := fun z' => cutoffNonlin p gp.R_g n (combCLM z', v)
  have hfz_eq : (fun b => src b t) = fun b => Real.exp (gp.ηmax * t.val) • fz (Real.exp (-η₁ * t.val) • w₁ b t) :=
    funext fun b => by rw [hsrc_def b]; exact compHistP_histNonlin_eval gp n hηm_pos.le (q := (b, v)) _ hv t
  have hfz_d : DifferentiableAt ℝ fz (Real.exp (-η₁ * t.val) • w₁ a t) := by
    have hsm := (gp.hcut_smooth n).contDiffOn_one
    have hmem : (combCLM (Real.exp (-η₁ * t.val) • w₁ a t), v) ∈ univ ×ˢ Metric.ball (0 : X) gp.R_g :=
      ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩
    have hd := (hsm.differentiableOn one_ne_zero _ hmem).differentiableAt
      ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hmem)
    exact DifferentiableAt.comp (g := cutoffNonlin p gp.R_g n)
      (f := fun z' : ℝ × X => (combCLM z', v)) (Real.exp (-η₁ * t.val) • w₁ a t) hd
      (combCLM.differentiableAt.prodMk (differentiableAt_const v))
  let ev1 : Hist (ℝ × X) →L[ℝ] ℝ × X := BoundedContinuousFunction.evalCLM ℝ t
  have hwt : HasDerivAt (fun b => Real.exp (-η₁ * t.val) • w₁ b t)
      (Real.exp (-η₁ * t.val) • deriv w₁ a t) a :=
    (ev1.hasFDerivAt.comp_hasDerivAt a (hw1_diff a).hasDerivAt).const_smul (Real.exp (-η₁ * t.val))
  have h2 : HasDerivAt (fun b => src b t)
      (Real.exp (gp.ηmax * t.val) • fderiv ℝ fz (Real.exp (-η₁ * t.val) • w₁ a t)
        (Real.exp (-η₁ * t.val) • deriv w₁ a t)) a := by
    rw [hfz_eq]; exact (hfz_d.hasFDerivAt.comp_hasDerivAt a hwt).const_smul (Real.exp (gp.ηmax * t.val))
  have heq := h1.unique h2
  rw [heq, map_smul, smul_smul, ← Real.exp_add,
    show gp.ηmax * t.val + -η₁ * t.val = (gp.ηmax - η₁) * t.val by ring,
    show deriv w₂ a t = Real.exp ((gp.ηmax - η₁) * t.val) • deriv w₁ a t by
      rw [(hdw2_eq_emb a).deriv, histEmbed_apply]]
  rw [map_smul]

private lemma histFix_deriv_src_sub {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {M₂_cut : ℝ} (hM₂_nn : 0 ≤ M₂_cut)
    (hD2_0 : ∀ z ∈ univ ×ˢ Metric.ball (0 : X) gp.R_g,
      ‖fderiv ℝ (fderiv ℝ (cutoffNonlin p gp.R_g 0)) z‖ ≤ M₂_cut)
    {v : X} (hv : ‖v‖ < gp.R_g)
    {w₁ w₂ : ℝ → Hist (ℝ × X)} {src : ℝ → Hist X}
    (hη1_pos : 0 < gp.ηmax / 2) (hη1_le : gp.ηmax / 2 ≤ gp.ηmax)
    (hw1_diff : ∀ a : ℝ, DifferentiableAt ℝ w₁ a)
    (hw1_lip : ∀ b₁ b₂ : ℝ, ‖w₁ b₁ - w₁ b₂‖ ≤ 2 * |b₁ - b₂|)
    (hdw1_bd : ∀ a : ℝ, ‖deriv w₁ a‖ ≤ 2)
    (hdw2_eq_emb : ∀ a : ℝ, HasDerivAt w₂ (histEmbed (ℝ × X) hη1_le (deriv w₁ a)) a)
    (hsrc_def : ∀ b : ℝ, src b = compHistP (gp.ηmax / 2) gp.ηmax (histNonlin p gp n) (w₁ b, (b, v)))
    (hsrc_cd : ∀ a : ℝ, DifferentiableAt ℝ src a)
    (a₁ a₂ : ℝ) :
    ‖deriv src a₁ - deriv src a₂‖ ≤
      (2 * gp.C₁ * gp.R_g) * ‖deriv w₂ a₁ - deriv w₂ a₂‖ + 16 * M₂_cut * |a₁ - a₂| := by
  let η₁ := gp.ηmax / 2
  let fz : ℝ × X → X := fun z' => cutoffNonlin p gp.R_g n (combCLM z', v)
  refine (BoundedContinuousFunction.norm_le (by have := gp.hC₁_pos; have := gp.hR_pos; positivity)).mpr fun t => ?_
  change ‖deriv src a₁ t - deriv src a₂ t‖ ≤ _
  rw [histFix_deriv_src_eval hL gp n hη1_pos hη1_le hv hw1_diff hdw2_eq_emb hsrc_def hsrc_cd a₁ t,
    histFix_deriv_src_eval hL gp n hη1_pos hη1_le hv hw1_diff hdw2_eq_emb hsrc_def hsrc_cd a₂ t]
  set z₁ := Real.exp (-η₁ * t.val) • w₁ a₁ t
  set z₂ := Real.exp (-η₁ * t.val) • w₁ a₂ t
  set D₁ := fderiv ℝ fz z₁
  set D₂ := fderiv ℝ fz z₂
  rw [show D₁ (deriv w₂ a₁ t) - D₂ (deriv w₂ a₂ t) =
    D₁ (deriv w₂ a₁ t - deriv w₂ a₂ t) + (D₁ - D₂) (deriv w₂ a₂ t) by rw [map_sub, sub_apply]; abel]
  have hD1_bd : ‖D₁‖ ≤ 2 * gp.C₁ * gp.R_g := by
    have hsm := (gp.hcut_smooth n).contDiffOn_one
    have hmem : (combCLM z₁, v) ∈ univ ×ˢ Metric.ball (0 : X) gp.R_g :=
      ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩
    have hd : DifferentiableAt ℝ (fun u' => cutoffNonlin p gp.R_g n (u', v)) (combCLM z₁) :=
      DifferentiableAt.comp (g := cutoffNonlin p gp.R_g n) (f := fun u' => (u', v)) (combCLM z₁)
        ((hsm.differentiableOn one_ne_zero _ hmem).differentiableAt
          ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hmem))
        ((hasFDerivAt_id _).prodMk (hasFDerivAt_const v _)).differentiableAt
    have hfd : D₁ = (fderiv ℝ (fun u' => cutoffNonlin p gp.R_g n (u', v)) (combCLM z₁)).comp combCLM :=
      (hd.hasFDerivAt.comp z₁ combCLM.hasFDerivAt).fderiv
    rw [hfd]
    calc _ ≤ ‖fderiv ℝ (fun u' => cutoffNonlin p gp.R_g n (u', v)) (combCLM z₁)‖ * ‖combCLM‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (gp.C₁ * gp.R_g) * 2 := mul_le_mul (gp.hcut_Du n _ _ hv) norm_combCLM_le (norm_nonneg _)
          (mul_nonneg gp.hC₁_pos.le gp.hR_pos.le)
      _ = 2 * gp.C₁ * gp.R_g := by ring
  have ht1 : ‖D₁ (deriv w₂ a₁ t - deriv w₂ a₂ t)‖ ≤ (2 * gp.C₁ * gp.R_g) * ‖deriv w₂ a₁ - deriv w₂ a₂‖ :=
    (D₁.le_opNorm _).trans (mul_le_mul hD1_bd
      (BoundedContinuousFunction.norm_coe_le_norm (deriv w₂ a₁ - deriv w₂ a₂) t)
      (norm_nonneg _) (by have := gp.hC₁_pos; have := gp.hR_pos; positivity))
  have ht2 : ‖(D₁ - D₂) (deriv w₂ a₂ t)‖ ≤ 16 * M₂_cut * |a₁ - a₂| := by
    have hdw_eq : deriv w₂ a₂ t = Real.exp (η₁ * t.val) • deriv w₁ a₂ t := by
      rw [(hdw2_eq_emb a₂).deriv, histEmbed_apply]; congr 2; dsimp only [η₁]; ring
    rw [hdw_eq, map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hlip := histNonlin_Dz_lip gp hM₂_nn hD2_0 n hv z₁ z₂
    have hzn : Real.exp (η₁ * t.val) * ‖z₁ - z₂‖ = ‖w₁ a₁ t - w₁ a₂ t‖ := by
      rw [show z₁ - z₂ = Real.exp (-η₁ * t.val) • (w₁ a₁ t - w₁ a₂ t) by dsimp only [z₁, z₂]; rw [← smul_sub],
        norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
        show η₁ * t.val + -η₁ * t.val = 0 by ring, Real.exp_zero, one_mul]
    calc Real.exp (η₁ * t.val) * ‖(D₁ - D₂) (deriv w₁ a₂ t)‖
        ≤ Real.exp (η₁ * t.val) * (‖D₁ - D₂‖ * ‖deriv w₁ a₂ t‖) :=
          mul_le_mul_of_nonneg_left ((D₁ - D₂).le_opNorm _) (Real.exp_pos _).le
      _ ≤ Real.exp (η₁ * t.val) * ((4 * M₂_cut * ‖z₁ - z₂‖) * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hlip
            ((BoundedContinuousFunction.norm_coe_le_norm (deriv w₁ a₂) t).trans (hdw1_bd a₂))
            (norm_nonneg _) (by positivity)) (Real.exp_pos _).le
      _ = 8 * M₂_cut * (Real.exp (η₁ * t.val) * ‖z₁ - z₂‖) := by ring
      _ = 8 * M₂_cut * ‖w₁ a₁ t - w₁ a₂ t‖ := by rw [hzn]
      _ ≤ 8 * M₂_cut * (2 * |a₁ - a₂|) :=
          mul_le_mul_of_nonneg_left ((BoundedContinuousFunction.norm_coe_le_norm (w₁ a₁ - w₁ a₂) t).trans
            (hw1_lip a₁ a₂)) (by positivity)
      _ = 16 * M₂_cut * |a₁ - a₂| := by ring
  exact (norm_add_le _ _).trans (add_le_add ht1 ht2)

private lemma histFix_deriv_w2_eq {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {η₁ : ℝ} (_hη1_pos : 0 < η₁) (hη1_le : η₁ ≤ gp.ηmax)
    (hη1_mem : η₁ ∈ Icc gp.η₀ gp.ηmax) (hηm_mem : gp.ηmax ∈ Icc gp.η₀ gp.ηmax)
    (hηm_pos : 0 < gp.ηmax) (hηm_lt : gp.ηmax < μ p 1)
    {v : X} (hv : ‖v‖ < gp.R_g)
    {w₁ w₂ : ℝ → Hist (ℝ × X)} {src : ℝ → Hist X}
    (hw1_def : ∀ b : ℝ, w₁ b = histFix p hL gp n (b, v) η₁)
    (hw2_def : ∀ b : ℝ, w₂ b = histFix p hL gp n (b, v) gp.ηmax)
    (hsrc_def : ∀ b : ℝ, src b = compHistP η₁ gp.ηmax (histNonlin p gp n) (w₁ b, (b, v)))
    (hsrc_cd : ∀ a : ℝ, DifferentiableAt ℝ src a) (a : ℝ) :
    deriv w₂ a = lpInit p hL gp.ηmax hηm_pos n (1, 0) +
      lpOp p hL gp.ηmax hηm_pos hηm_lt (deriv src a) := by
  have hw2_eq_emb : ∀ b : ℝ, w₂ b = histEmbed (ℝ × X) hη1_le (w₁ b) := fun b => by
    rw [hw2_def b, hw1_def b]; exact (histFix_compat hL gp n (q := (b, v)) hv hη1_le hη1_mem hηm_mem).symm
  have hfix : w₂ = fun b => lpInit p hL gp.ηmax hηm_pos n (b, v) +
      lpOp p hL gp.ηmax hηm_pos hηm_lt (src b) := funext fun b => by
    have hf : w₂ b = lpInit p hL gp.ηmax hηm_pos n (b, v) +
        lpOp p hL gp.ηmax hηm_pos hηm_lt (compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (w₂ b, (b, v))) := by
      rw [hw2_def b]; exact histFix_eq hL gp n (q := (b, v)) hv hηm_mem
    have hsrc_eq : compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (w₂ b, (b, v)) = src b := by
      rw [hsrc_def b]; refine BoundedContinuousFunction.ext fun t => ?_
      change compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (w₂ b, (b, v)) t =
        compHistP η₁ gp.ηmax (histNonlin p gp n) (w₁ b, (b, v)) t
      rw [compHistP_histNonlin_eval gp n hηm_pos.le (q := (b, v)) _ hv t,
        compHistP_histNonlin_eval gp n hηm_pos.le (q := (b, v)) _ hv t, hw2_eq_emb b, histEmbed_apply, smul_smul,
        ← Real.exp_add, show -gp.ηmax * t.val + (gp.ηmax - η₁) * t.val = -η₁ * t.val by ring]
    exact hf.trans (congrArg (lpInit p hL gp.ηmax hηm_pos n (b, v) + ·)
      (congrArg (lpOp p hL gp.ηmax hηm_pos hηm_lt) hsrc_eq))
  have hlin_d : HasDerivAt (fun b : ℝ => lpInit p hL gp.ηmax hηm_pos n (b, v))
      (lpInit p hL gp.ηmax hηm_pos n (1, 0)) a :=
    (lpInit p hL gp.ηmax hηm_pos n).hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a v))
  have hop_d : HasDerivAt (fun b : ℝ => lpOp p hL gp.ηmax hηm_pos hηm_lt (src b))
      (lpOp p hL gp.ηmax hηm_pos hηm_lt (deriv src a)) a :=
    (lpOp p hL gp.ηmax hηm_pos hηm_lt).hasFDerivAt.comp_hasDerivAt a (hsrc_cd a).hasDerivAt
  have hsum_d : HasDerivAt (fun b => lpInit p hL gp.ηmax hηm_pos n (b, v) +
      lpOp p hL gp.ηmax hηm_pos hηm_lt (src b))
      (lpInit p hL gp.ηmax hηm_pos n (1, 0) + lpOp p hL gp.ηmax hηm_pos hηm_lt (deriv src a)) a :=
    hlin_d.add hop_d
  rw [← hfix] at hsum_d
  exact hsum_d.deriv

/-- Rank-uniform Lipschitz bound on `a ↦ deriv (fun b => g.U b v) a` without assuming `speed = 0`. -/
theorem graphU_deriv_a_lip {p : Model} (hL : 0 < p.L) (gp : GraphParams p) :
    ∃ L_Ua > (0 : ℝ), ∀ (n : ℕ) {a₁ a₂ : ℝ} {v : X}, ‖v‖ < gp.R_g →
      ‖deriv (fun b => graphU p hL gp n b v) a₁ - deriv (fun b => graphU p hL gp n b v) a₂‖ ≤
        L_Ua * |a₁ - a₂| := by
  obtain ⟨M₂_cut, hM₂_nn, hD2_0⟩ := (gp.hcut_smooth 0).2.2.2.1
  let K_lp : ℝ := max gp.η₀⁻¹ (μ p 1 - gp.ηmax)⁻¹
  have hK_lp_nn : 0 ≤ K_lp := le_max_of_le_left (inv_nonneg.mpr gp.hη₀_pos.le)
  let L_Ua : ℝ := 32 * K_lp * M₂_cut + 1
  refine ⟨L_Ua, by positivity, ?_⟩
  intro n a₁ a₂ v hv
  let η₁ := gp.ηmax / 2
  have hη1_pos : 0 < η₁ := by dsimp only [η₁]; rw [gp.hηmax_eq]; have := mu_pos hL one_pos; positivity
  have hη1_le : η₁ ≤ gp.ηmax := by have h := hη1_pos; dsimp only [η₁] at h ⊢; linarith only [h]
  have hη1_ge_nl : (nlWeight 1 : ℝ) * gp.η₀ ≤ η₁ := by
    have hw : 2 * nlWeight 1 ≤ nlWeight 5 := by decide
    have hwr : (2 : ℝ) * (nlWeight 1 : ℝ) ≤ (nlWeight 5 : ℝ) := by exact_mod_cast hw
    dsimp only [η₁]; nlinarith only [gp.hη_range, gp.hη₀_pos, hwr]
  have hη1_mem : η₁ ∈ Icc gp.η₀ gp.ηmax :=
    ⟨by have : (1 : ℝ) ≤ (nlWeight 1 : ℝ) := by exact_mod_cast nlWeight_pos 1
        nlinarith only [hη1_ge_nl, gp.hη₀_pos, this], hη1_le⟩
  have hηm_mem : gp.ηmax ∈ Icc gp.η₀ gp.ηmax := hηmax_mem gp
  have hηm_pos : 0 < gp.ηmax := lt_of_lt_of_le gp.hη₀_pos hηm_mem.1
  have hηm_lt : gp.ηmax < μ p 1 := by linarith only [gp.hηmax_eq, mu_pos hL one_pos]
  let w₁ : ℝ → Hist (ℝ × X) := fun a => histFix p hL gp n (a, v) η₁
  let w₂ : ℝ → Hist (ℝ × X) := fun a => histFix p hL gp n (a, v) gp.ηmax
  have hw1_cd : ContDiffOn ℝ 1 (fun q : ℝ × X => histFix p hL gp n q η₁) (univ ×ˢ Metric.ball (0 : X) gp.R_g) :=
    histFix_contDiffOn_eta1 hL gp n
  have hmem_q : ∀ a : ℝ, (a, v) ∈ univ ×ˢ Metric.ball (0 : X) gp.R_g :=
    fun _ => ⟨trivial, by rw [Metric.mem_ball, dist_zero_right]; exact hv⟩
  have hw1_diff : ∀ a : ℝ, DifferentiableAt ℝ w₁ a := fun a =>
    DifferentiableAt.comp (g := fun q : ℝ × X => histFix p hL gp n q η₁) (f := fun b : ℝ => (b, v)) a
      ((hw1_cd.contDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
        (hmem_q a))).differentiableAt one_ne_zero)
      ((hasFDerivAt_id a).prodMk (hasFDerivAt_const v a)).differentiableAt
  have hw1_lip : ∀ b₁ b₂ : ℝ, ‖w₁ b₁ - w₁ b₂‖ ≤ 2 * |b₁ - b₂| :=
    fun b₁ b₂ => norm_histFix_sub_a_eta hL gp n hη1_mem b₁ b₂ hv
  have hdw1_bd : ∀ a : ℝ, ‖deriv w₁ a‖ ≤ 2 := fun a => by
    have hlip : LipschitzWith (2 : NNReal) w₁ := lipschitzWith_iff_dist_le_mul.mpr fun b₁ b₂ => by
      simpa [dist_eq_norm, Real.dist_eq] using hw1_lip b₁ b₂
    exact (norm_deriv_le_of_lipschitz hlip).trans_eq (by norm_num)
  have hdw2_eq_emb : ∀ a : ℝ, HasDerivAt w₂ (histEmbed (ℝ × X) hη1_le (deriv w₁ a)) a := fun a => by
    have heq : w₂ = (histEmbed (ℝ × X) hη1_le) ∘ w₁ :=
      funext fun b => (histFix_compat hL gp n (q := (b, v)) hv hη1_le hη1_mem hηm_mem).symm
    rw [heq]; exact (histEmbed (ℝ × X) hη1_le).hasFDerivAt.comp_hasDerivAt a (hw1_diff a).hasDerivAt
  let src : ℝ → Hist X := fun a => compHistP η₁ gp.ηmax (histNonlin p gp n) (w₁ a, (a, v))
  have hsrc_cd : ∀ a : ℝ, DifferentiableAt ℝ src a := fun a => by
    have hsm1 : ScaleSmoothOn 1 (univ ×ˢ (univ ×ˢ Metric.ball (0 : X) gp.R_g)) (histNonlin p gp n) :=
      (histNonlin_smooth gp n).of_succ.of_succ.of_succ.of_succ
    have hmul2 : ((1 + 1 : ℕ) : ℝ) * η₁ ≤ gp.ηmax := by dsimp only [η₁]; linarith only [hη1_pos]
    have hc := contDiffOn_compHistP 1 (isOpen_univ.prod Metric.isOpen_ball)
      (convex_univ.prod (convex_ball 0 gp.R_g)) hsm1 hη1_pos hmul2
    have hmem_p : (w₁ a, (a, v)) ∈ univ ×ˢ (univ ×ˢ Metric.ball (0 : X) gp.R_g) :=
      ⟨trivial, trivial, by rw [Metric.mem_ball, dist_zero_right]; exact hv⟩
    have hcd_p : DifferentiableAt ℝ (compHistP η₁ gp.ηmax (histNonlin p gp n)) (w₁ a, (a, v)) :=
      (hc.contDiffAt ((isOpen_univ.prod (isOpen_univ.prod Metric.isOpen_ball)).mem_nhds hmem_p)).differentiableAt one_ne_zero
    exact DifferentiableAt.comp
      (g := compHistP η₁ gp.ηmax (histNonlin p gp n))
      (f := fun b : ℝ => (w₁ b, (b, v))) a hcd_p
      ((hw1_diff a).prodMk ((hasFDerivAt_id a).prodMk (hasFDerivAt_const v a)).differentiableAt)
  have hdw2_fix : ∀ a : ℝ, deriv w₂ a = lpInit p hL gp.ηmax hηm_pos n (1, 0) +
      lpOp p hL gp.ηmax hηm_pos hηm_lt (deriv src a) := fun a =>
    histFix_deriv_w2_eq hL gp n hη1_pos hη1_le hη1_mem hηm_mem hηm_pos hηm_lt hv
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hsrc_cd a
  have hdsrc_sub := histFix_deriv_src_sub hL gp n hM₂_nn hD2_0 hv hη1_pos hη1_le
    hw1_diff hw1_lip hdw1_bd hdw2_eq_emb (fun _ => rfl) hsrc_cd a₁ a₂
  have hK_le : ‖lpOp p hL gp.ηmax hηm_pos hηm_lt‖ ≤ K_lp :=
    (norm_lpOp_le hL hηm_pos hηm_lt).trans (max_le_max (inv_anti₀ gp.hη₀_pos hηm_mem.1) le_rfl)
  have hdw2_sub : ‖deriv w₂ a₁ - deriv w₂ a₂‖ ≤ 32 * K_lp * M₂_cut * |a₁ - a₂| := by
    have heq : deriv w₂ a₁ - deriv w₂ a₂ =
        lpOp p hL gp.ηmax hηm_pos hηm_lt (deriv src a₁ - deriv src a₂) := by
      rw [hdw2_fix a₁, hdw2_fix a₂, map_sub]; abel
    have h1 : ‖deriv w₂ a₁ - deriv w₂ a₂‖ ≤
        (K_lp * (2 * gp.C₁ * gp.R_g)) * ‖deriv w₂ a₁ - deriv w₂ a₂‖ + 16 * K_lp * M₂_cut * |a₁ - a₂| := by
      have hraw := ((lpOp p hL gp.ηmax hηm_pos hηm_lt).le_opNorm (deriv src a₁ - deriv src a₂)).trans
        (mul_le_mul hK_le hdsrc_sub (norm_nonneg _) hK_lp_nn)
      rw [← heq] at hraw
      exact hraw.trans_eq (by ring)
    have hhalf : (K_lp * (2 * gp.C₁ * gp.R_g)) * ‖deriv w₂ a₁ - deriv w₂ a₂‖ ≤
        (1 / 2 : ℝ) * ‖deriv w₂ a₁ - deriv w₂ a₂‖ :=
      mul_le_mul_of_nonneg_right gp.hK_small (norm_nonneg _)
    linarith only [h1, hhalf]
  have hUd_eq : ∀ a : ℝ, deriv (fun b => graphU p hL gp n b v) a =
      flat 1 + ((ContinuousLinearMap.snd ℝ ℝ X).comp (histEval0 (ℝ × X))) (deriv w₂ a) := fun a => by
    let ev0 := (ContinuousLinearMap.snd ℝ ℝ X).comp (histEval0 (ℝ × X))
    have hf : HasDerivAt (fun b => graphFluct p hL gp n b v) (ev0 (deriv w₂ a)) a :=
      ev0.hasFDerivAt.comp_hasDerivAt a (hdw2_eq_emb a).differentiableAt.hasDerivAt
    have hfl : HasDerivAt flat (flat 1) a :=
      (((hasDerivAt_id a).smul_const (flat 1)).congr_deriv (one_smul ℝ (flat 1))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun b => by
          change flat b = b • flat 1
          ext j; by_cases hj : j = 0 <;> simp [flat_apply, hj])
    exact (hfl.add hf).deriv
  rw [hUd_eq a₁, hUd_eq a₂, add_sub_add_left_eq_sub, ← map_sub]
  have hev0_le : ‖((ContinuousLinearMap.snd ℝ ℝ X).comp (histEval0 (ℝ × X))) (deriv w₂ a₁ - deriv w₂ a₂)‖ ≤
      ‖deriv w₂ a₁ - deriv w₂ a₂‖ := by
    calc _ ≤ ‖(deriv w₂ a₁ - deriv w₂ a₂) zeroIic‖ := le_max_right _ _
      _ ≤ ‖deriv w₂ a₁ - deriv w₂ a₂‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
  exact hev0_le.trans (hdw2_sub.trans (by dsimp only [L_Ua]; linarith only [abs_nonneg (a₁ - a₂)]))

/-- Rank-uniform Lipschitz bound on `a ↦ deriv (fun b => speed p n g b v) a` and quadratic
Taylor remainder `|speed a v - Aa(a₋, v) * (a - a₋)| ≤ L_sp2 * (a - a₋)^2` (NO `speed = 0` assumed). -/
theorem speed_a_taylor_ball {p : Model} (ip : IncomingParams p) (ha : admissible p) :
    ∃ r_sp2 > (0 : ℝ), r_sp2 ≤ min ip.rp.fc.fb.A₀ (min ip.rp.fc.fb.V₀ ip.R_inc) ∧
    ∃ L_sp2 > (0 : ℝ),
      ∀ (n : ℕ) {a₁ a₂ : ℝ} {v : X},
        let g := buildChart ip.rp.fc n
        |a₁| < r_sp2 → |a₂| < r_sp2 → ‖v‖ < r_sp2 →
        |deriv (fun b => speed p n g b v) a₁ - deriv (fun b => speed p n g b v) a₂| ≤
          L_sp2 * |a₁ - a₂| ∧
        (speed p n g a₁ v = 0 →
          |speed p n g a₂ v - deriv (fun b => speed p n g b v) a₁ * (a₂ - a₁)| ≤
            L_sp2 * (a₂ - a₁) ^ 2) := by
  have hL : 0 < p.L := ha.1
  let fc := ip.rp.fc; let gp := fc.fb.gp
  obtain ⟨r_op, hr_op, hr_op_le, L_op, hL_op, hop⟩ := exists_op_lip_ball ip ha
  obtain ⟨L_Ua, hL_Ua, hUa_lip⟩ := graphU_deriv_a_lip hL gp
  let r_sp2 := min (min fc.fb.A₀ (min fc.fb.V₀ ip.R_inc)) (r_op / (1 + gp.C_v + 1))
  have hr_sp2 : 0 < r_sp2 :=
    lt_min (lt_min fc.fb.hA₀_pos (lt_min fc.fb.hV₀_pos ip.hR_inc_pos))
      (div_pos hr_op (by have := gp.hC_v_pos; positivity))
  have hr_sp2_op : r_sp2 * (1 + gp.C_v + 1) ≤ r_op :=
    (le_div_iff₀ (by have := gp.hC_v_pos; positivity)).mp (min_le_right _ _)
  have hr_sp2_le_op : r_sp2 ≤ r_op := by
    have := gp.hC_v_pos; nlinarith only [hr_sp2, hr_sp2_op, this]
  have hμ1 := mu_pos hL one_pos
  let L_sp2 := L_op * (5 / 4) + (μ p 1 / 16) * L_Ua + 1
  refine ⟨r_sp2, hr_sp2, min_le_left _ _, L_sp2, by positivity, ?_⟩
  intro n a₁ a₂ v g ha₁ ha₂ hv
  have hU_lt_op : ∀ b : ℝ, |b| < r_sp2 → ‖g.U b v‖ < r_op := fun b hb => by
    have hv_gp : ‖v‖ < gp.V_g := lt_of_lt_of_le (lt_of_lt_of_le hv ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) fc.fb.hV₀_le
    have hv_R : ‖v‖ < gp.R_g := lt_of_lt_of_le hv_gp gp.hV_le_R
    have h1 : ‖g.U b v‖ ≤ |b| + gp.C_v * ‖v‖ := by
      change ‖flat b + graphFluct p hL gp n b v‖ ≤ _
      exact (norm_add_le _ _).trans (by
        rw [FoldExit.Spectral.norm_flat]
        exact add_le_add le_rfl ((norm_graphFluct_le_Q hL gp n b hv_R).trans
          (mul_le_mul_of_nonneg_left (norm_Q_le v) gp.hC_v_pos.le)))
    have h1a := mul_le_mul_of_nonneg_left hv.le gp.hC_v_pos.le
    nlinarith only [h1, hb, h1a, hr_sp2, hr_sp2_op, gp.hC_v_pos]
  have hda_lip : ∀ {b₁ b₂ : ℝ}, |b₁| < r_sp2 → |b₂| < r_sp2 →
      |deriv (fun b => speed p n g b v) b₁ - deriv (fun b => speed p n g b v) b₂| ≤
        L_sp2 * |b₁ - b₂| := fun {b₁ b₂} hb₁ hb₂ => by
    have hub₁ := hU_lt_op b₁ hb₁
    have hub₂ := hU_lt_op b₂ hb₂
    have hv_gp : ‖v‖ < gp.V_g := lt_of_lt_of_le (lt_of_lt_of_le hv ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) fc.fb.hV₀_le
    have hv_R : ‖v‖ < gp.R_g := lt_of_lt_of_le hv_gp gp.hV_le_R
    have hder_sp : ∀ b : ℝ, ‖g.U b v‖ < ip.R_inc →
        deriv (fun s => speed p n g s v) b =
          avg (fderiv ℝ (fun u' => F p n 0 u' v) (g.U b v) (deriv (fun s => g.U s v) b)) := fun b hub => by
      have hs : safe p 0 (g.U b v) v := ip.hsafe_ball 0 ⟨le_rfl, ip.he_safe_pos.le⟩ _ _ hub
        (lt_of_lt_of_le hv ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      have hFd := ((contDiffAt_F hL n hs).differentiableAt (by simp)).hasFDerivAt.comp
        (g := fun z : ℝ × X × X => F p n z.1 z.2.1 z.2.2)
        (f := fun u' : X => ((0 : ℝ), u', v)) (g.U b v)
        ((hasFDerivAt_const (0 : ℝ) (g.U b v)).prodMk
          ((hasFDerivAt_id (g.U b v)).prodMk (hasFDerivAt_const v (g.U b v))))
      have hUd := ((contDiffAt_graphU_five hL gp n b hv_R).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt b
        ((hasDerivAt_id b).prodMk (hasDerivAt_const b v))
      have hUd_u : HasDerivAt (fun s : ℝ => g.U s v) (deriv (fun s => g.U s v) b) b :=
        hUd.differentiableAt.hasDerivAt
      have hFu_d : HasFDerivAt (fun u' : X => F p n 0 u' v) (fderiv ℝ (fun u' : X => F p n 0 u' v) (g.U b v)) (g.U b v) :=
        hFd.differentiableAt.hasFDerivAt
      exact (avgCLM.hasFDerivAt.comp_hasDerivAt b (hFu_d.comp_hasDerivAt b hUd_u)).deriv
    have hR1 : ‖g.U b₁ v‖ < ip.R_inc := lt_of_lt_of_le hub₁ hr_op_le
    have hR2 : ‖g.U b₂ v‖ < ip.R_inc := lt_of_lt_of_le hub₂ hr_op_le
    rw [hder_sp b₁ hR1, hder_sp b₂ hR2]
    have h1 := hop n (lt_of_lt_of_le hb₁ hr_sp2_le_op) (lt_of_lt_of_le hb₂ hr_sp2_le_op)
      (lt_of_lt_of_le hv hr_sp2_le_op) (lt_of_lt_of_le hv hr_sp2_le_op) hub₁ hub₂
    set Fu₁ := fderiv ℝ (fun u' => F p n 0 u' v) (g.U b₁ v)
    set Fu₂ := fderiv ℝ (fun u' => F p n 0 u' v) (g.U b₂ v)
    set Ua₁ := deriv (fun s => g.U s v) b₁
    set Ua₂ := deriv (fun s => g.U s v) b₂
    have hUa2_bd : ‖Ua₂‖ ≤ 5 / 4 := norm_deriv_graphU_a_le hL gp n b₂ hv_R
    have havg_sub : |avg (Fu₁ Ua₁) - avg (Fu₂ Ua₂)| ≤ ‖Fu₁ Ua₁ - Fu₂ Ua₂‖ := by
      simpa [avg] using lp.norm_apply_le_norm (by simp) (Fu₁ Ua₁ - Fu₂ Ua₂) 0
    have hsp_eq : Fu₁ Ua₁ - Fu₂ Ua₂ = (Fu₁ - Fu₂) Ua₂ + Fu₁ (Ua₁ - Ua₂) := by
      rw [sub_apply, map_sub]; abel
    have hFu_sub : ‖Fu₁ - Fu₂‖ ≤ L_op * |b₁ - b₂| := by simpa only [sub_self, norm_zero, add_zero] using h1.2.1
    have hUa_sub : ‖Ua₁ - Ua₂‖ ≤ L_Ua * |b₁ - b₂| := hUa_lip n hv_R
    have ht1 : ‖(Fu₁ - Fu₂) Ua₂‖ ≤ L_op * (5 / 4) * |b₁ - b₂| :=
      ((Fu₁ - Fu₂).le_opNorm Ua₂).trans ((mul_le_mul hFu_sub hUa2_bd (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have ht2 : ‖Fu₁ (Ua₁ - Ua₂)‖ ≤ (μ p 1 / 16) * L_Ua * |b₁ - b₂| :=
      (Fu₁.le_opNorm _).trans ((mul_le_mul h1.1 hUa_sub (norm_nonneg _) (by positivity)).trans_eq (by ring))
    exact havg_sub.trans (hsp_eq ▸ (norm_add_le _ _).trans (by dsimp only [L_sp2]; linarith only [ht1, ht2, abs_nonneg (b₁ - b₂)]))
  refine ⟨hda_lip ha₁ ha₂, fun hsp0 => ?_⟩
  let φ : ℝ → ℝ := fun b => speed p n g b v
  have hseg_a : ∀ t ∈ Icc (0 : ℝ) 1, |a₁ + t * (a₂ - a₁)| < r_sp2 := fun t ht => by
    by_cases ht0 : t = 0
    · simp [ht0, ha₁]
    · by_cases ht1 : t = 1
      · simp [ht1, ha₂]
      · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have htm : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
        have h1 := abs_lt.mp ha₁; have h2 := abs_lt.mp ha₂
        have heq : a₁ + t * (a₂ - a₁) = (1 - t) * a₁ + t * a₂ := by ring
        rw [heq, abs_lt]; constructor <;> nlinarith only [htp, htm, h1.1, h1.2, h2.1, h2.2]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt φ ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ (a₁ + t * (a₂ - a₁)))))
        (a₁ + t * (a₂ - a₁)) := fun t ht => by
    have ha_0 : |a₁ + t * (a₂ - a₁)| < fc.fb.A₀ := lt_of_lt_of_le (hseg_a t ht) ((min_le_left _ _).trans (min_le_left _ _))
    have hv_0 : ‖v‖ < fc.fb.V₀ := lt_of_lt_of_le hv ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hcd := (contDiffAt_speed_five_chart fc n ha_0 hv_0).differentiableAt (by norm_num)
    have hd1 : HasDerivAt φ (deriv φ (a₁ + t * (a₂ - a₁))) (a₁ + t * (a₂ - a₁)) :=
      (hcd.hasFDerivAt.comp_hasDerivAt (f := fun b : ℝ => (b, v)) _ ((hasDerivAt_id _).prodMk (hasDerivAt_const _ v))).differentiableAt.hasDerivAt
    exact hd1.hasFDerivAt
  have hlip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ (a₁ + t * (a₂ - a₁))) -
       ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ a₁)‖ ≤
        L_sp2 * (t * ‖a₂ - a₁‖) := fun t ht => by
    have hnorm : ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ (a₁ + t * (a₂ - a₁))) -
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ a₁)‖ ≤
        |deriv φ (a₁ + t * (a₂ - a₁)) - deriv φ a₁| :=
      ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun r => by
        simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
          smul_eq_mul, Real.norm_eq_abs]
        change |r * deriv φ (a₁ + t * (a₂ - a₁)) - r * deriv φ a₁| ≤ _
        rw [← mul_sub, abs_mul, mul_comm]
    have h1 := hda_lip (hseg_a t ht) ha₁
    rw [show a₁ + t * (a₂ - a₁) - a₁ = t * (a₂ - a₁) by ring, abs_mul, abs_of_nonneg ht.1] at h1
    exact hnorm.trans (h1.trans_eq (by rw [Real.norm_eq_abs]))
  have hraw := norm_taylor_rem_of_fderiv_lip (f := φ) (v₁ := a₁) (v₂ := a₂)
    (Df := fun b => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ b))
    (by positivity) (fun t ht => by simpa only [smul_eq_mul] using hd t ht) hlip
  have hraw' : |φ a₂ - φ a₁ - deriv φ a₁ * (a₂ - a₁)| ≤ L_sp2 * (a₂ - a₁) ^ 2 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      ContinuousLinearMap.smulRight_apply,
      show (1 : ℝ →L[ℝ] ℝ) (a₂ - a₁) = a₂ - a₁ from rfl,
      smul_eq_mul, mul_comm (a₂ - a₁)] at hraw
    exact hraw
  simpa only [φ, hsp0, sub_zero] using hraw'

/-! ### 2. Pointwise, reduced, and coupled root-speed asymptotics (eq. 4.18) -/

private lemma sqrt_two_h2_diff {h2_v h2_st H : ℝ}
    (hv : 5 / 6 ≤ h2_v) (hs : 5 / 6 ≤ h2_st) (hH : 0 < H) :
    |Real.sqrt (2 * h2_v * H) - Real.sqrt (2 * h2_st * H)| ≤
      |h2_v - h2_st| * Real.sqrt (11 * (5 / 4 : ℝ)) * Real.sqrt H := by
  have hden_pos : 0 < Real.sqrt (2 * h2_v * H) + Real.sqrt (2 * h2_st * H) := by positivity
  have hfac : (Real.sqrt (2 * h2_v * H) - Real.sqrt (2 * h2_st * H)) *
      (Real.sqrt (2 * h2_v * H) + Real.sqrt (2 * h2_st * H)) = 2 * (h2_v - h2_st) * H := by
    have hv0 : 0 ≤ 2 * h2_v * H := by positivity
    have hs0 : 0 ≤ 2 * h2_st * H := by positivity
    nlinarith only [Real.sq_sqrt hv0, Real.sq_sqrt hs0]
  have hden_lo : 2 * Real.sqrt (5 / 3 * H) ≤ Real.sqrt (2 * h2_v * H) + Real.sqrt (2 * h2_st * H) := by
    have h1 : Real.sqrt (5 / 3 * H) ≤ Real.sqrt (2 * h2_v * H) :=
      Real.sqrt_le_sqrt (by nlinarith only [hv, hH])
    have h2 : Real.sqrt (5 / 3 * H) ≤ Real.sqrt (2 * h2_st * H) :=
      Real.sqrt_le_sqrt (by nlinarith only [hs, hH])
    linarith only [h1, h2]
  have hmul : |Real.sqrt (2 * h2_v * H) - Real.sqrt (2 * h2_st * H)| *
      (2 * Real.sqrt (5 / 3 * H)) ≤ 2 * |h2_v - h2_st| * H := by
    calc _ ≤ |Real.sqrt (2 * h2_v * H) - Real.sqrt (2 * h2_st * H)| *
            (Real.sqrt (2 * h2_v * H) + Real.sqrt (2 * h2_st * H)) :=
          mul_le_mul_of_nonneg_left hden_lo (abs_nonneg _)
      _ = |2 * (h2_v - h2_st) * H| := by rw [← abs_of_pos hden_pos, ← abs_mul, hfac]
      _ = 2 * |h2_v - h2_st| * H := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hH]
  have hsq_pos : 0 < Real.sqrt (5 / 3 * H) := Real.sqrt_pos.mpr (by positivity)
  have hdiv : |Real.sqrt (2 * h2_v * H) - Real.sqrt (2 * h2_st * H)| ≤
      |h2_v - h2_st| * Real.sqrt (3 / 5 * H) := by
    have hprod : |Real.sqrt (2 * h2_v * H) - Real.sqrt (2 * h2_st * H)| * Real.sqrt (5 / 3 * H) ≤
        |h2_v - h2_st| * H := by linarith only [hmul]
    have hrew : H = Real.sqrt (3 / 5 * H) * Real.sqrt (5 / 3 * H) := by
      rw [← Real.sqrt_mul (by positivity), show (3 / 5 : ℝ) * H * (5 / 3 * H) = H ^ 2 by ring,
        Real.sqrt_sq hH.le]
    have hprod' : |Real.sqrt (2 * h2_v * H) - Real.sqrt (2 * h2_st * H)| * Real.sqrt (5 / 3 * H) ≤
        |h2_v - h2_st| * Real.sqrt (3 / 5 * H) * Real.sqrt (5 / 3 * H) := by
      calc _ ≤ |h2_v - h2_st| * H := hprod
        _ = |h2_v - h2_st| * (Real.sqrt (3 / 5 * H) * Real.sqrt (5 / 3 * H)) := by rw [← hrew]
        _ = _ := by ring
    exact le_of_mul_le_mul_right hprod' hsq_pos
  have h35 : Real.sqrt (3 / 5 * H) ≤ Real.sqrt (11 * (5 / 4 : ℝ)) * Real.sqrt H := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) (Real.sqrt_nonneg _)
  exact hdiv.trans ((mul_le_mul_of_nonneg_left h35 (abs_nonneg _)).trans_eq (by ring))

private lemma weighted_triangle {x y z a b c d u v : ℝ}
    (hx : |x| ≤ a * u) (hy : |y| ≤ b * v) (hz : |z| ≤ c * (u + v))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : a + b + c ≤ d) :
    |x + y + z| ≤ d * (u + v) := by
  calc
    _ ≤ |x| + |y| + |z| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ a * (u + v) + b * (u + v) + c * (u + v) :=
      add_le_add (add_le_add
        (hx.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) ha))
        (hy.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hu) hb))) hz
    _ = (a + b + c) * (u + v) := by rw [add_mul, add_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (add_nonneg hu hv)

private lemma rootspeed_pointwise_combine
    {α_v α h2_v h2_st d1 H da_fold da_st dist_v L_h2 L_fl L_s : ℝ}
    (hαv : α_v ∈ Icc (3 / 4 : ℝ) (5 / 4))
    (hh2_v : h2_v ∈ Icc (5 / 6 : ℝ) (11 / 2))
    (hh2_st : h2_st ∈ Icc (5 / 6 : ℝ) (11 / 2))
    (hH_pos : 0 < H) (hda_sq : da_fold ^ 2 ≤ (12 / 5 : ℝ) * H)
    (hd1_ap : |d1 - Real.sqrt (2 * h2_v * H)| ≤ 2 * (L_h2 * da_fold) * da_fold)
    (hh2_d : |h2_v - h2_st| ≤ L_h2 * (L_fl + 1) * dist_v)
    (hα_d : |α_v - α| ≤ L_s * (da_st + dist_v))
    (ha_d : da_st ≤ Real.sqrt ((12 / 5 : ℝ) * H) + L_fl * dist_v)
    (hdist_nn : 0 ≤ dist_v) (hL_h2 : 0 < L_h2) (hL_fl : 0 < L_fl) (hL_s : 0 < L_s) :
    |α_v * d1 - α * Real.sqrt (2 * h2_st * H)| ≤
      ((5 / 4 : ℝ) * (2 * L_h2 * (12 / 5 : ℝ) + 2 * L_h2 * Real.sqrt (12 / 5 : ℝ) +
          L_h2 * (L_fl + 1) * Real.sqrt (11 * (5 / 4 : ℝ))) +
        L_s * (Real.sqrt (12 / 5 : ℝ) + L_fl + 1) * Real.sqrt (11 * (5 / 4 : ℝ)) + 1) *
      (H + dist_v * Real.sqrt H) := by
  have hαv_pos : 0 < α_v := by linarith only [hαv.1]
  have hsplit : α_v * d1 - α * Real.sqrt (2 * h2_st * H) =
      α_v * (d1 - Real.sqrt (2 * h2_v * H)) +
      α_v * (Real.sqrt (2 * h2_v * H) - Real.sqrt (2 * h2_st * H)) +
      (α_v - α) * Real.sqrt (2 * h2_st * H) := by ring
  rw [hsplit]
  have ht1 : |α_v * (d1 - Real.sqrt (2 * h2_v * H))| ≤
      (5 / 4 : ℝ) * (2 * L_h2 * (12 / 5 : ℝ) * H) := by
    rw [abs_mul, abs_of_pos hαv_pos]
    calc _ ≤ (5 / 4 : ℝ) * (2 * (L_h2 * da_fold) * da_fold) :=
          mul_le_mul hαv.2 hd1_ap (abs_nonneg _) (by norm_num)
      _ = (5 / 4 : ℝ) * (2 * L_h2 * da_fold ^ 2) := by ring
      _ ≤ (5 / 4 : ℝ) * (2 * L_h2 * ((12 / 5 : ℝ) * H)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hda_sq (by positivity)) (by norm_num)
      _ = (5 / 4 : ℝ) * (2 * L_h2 * (12 / 5 : ℝ) * H) := by ring
  have ht2 : |α_v * (Real.sqrt (2 * h2_v * H) - Real.sqrt (2 * h2_st * H))| ≤
      (5 / 4 : ℝ) * (L_h2 * (L_fl + 1) * Real.sqrt (11 * (5 / 4 : ℝ)) * (dist_v * Real.sqrt H)) := by
    rw [abs_mul, abs_of_pos hαv_pos]
    have hsr := sqrt_two_h2_diff hh2_v.1 hh2_st.1 hH_pos
    have hmul_sr := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh2_d (Real.sqrt_nonneg (11 * (5 / 4 : ℝ)))) (Real.sqrt_nonneg H)
    exact mul_le_mul hαv.2 (hsr.trans (hmul_sr.trans_eq (by ring))) (abs_nonneg _) (by norm_num)
  have ht3 : |(α_v - α) * Real.sqrt (2 * h2_st * H)| ≤
      L_s * (Real.sqrt (12 / 5 : ℝ) + L_fl + 1) * Real.sqrt (11 * (5 / 4 : ℝ)) *
        (H + dist_v * Real.sqrt H) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq_st : Real.sqrt (2 * h2_st * H) ≤ Real.sqrt (11 * (5 / 4 : ℝ)) * Real.sqrt H := by
      rw [Real.sqrt_mul (by linarith only [hh2_st.1] : 0 ≤ 2 * h2_st)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [hh2_st.2])) (Real.sqrt_nonneg _)
    have hsum_a : (da_st + dist_v) * Real.sqrt H ≤
        (Real.sqrt (12 / 5 : ℝ) + L_fl + 1) * (H + dist_v * Real.sqrt H) := by
      have hsr : Real.sqrt ((12 / 5 : ℝ) * H) * Real.sqrt H = Real.sqrt (12 / 5 : ℝ) * H := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12 / 5), mul_assoc, Real.mul_self_sqrt hH_pos.le]
      have h1 : (da_st + dist_v) * Real.sqrt H ≤
          Real.sqrt (12 / 5 : ℝ) * H + (L_fl + 1) * (dist_v * Real.sqrt H) := by
        rw [← hsr]
        exact (mul_le_mul_of_nonneg_right (add_le_add ha_d (le_refl dist_v)) (Real.sqrt_nonneg H)).trans_eq (by ring)
      have h2 : 0 ≤ Real.sqrt (12 / 5 : ℝ) * (dist_v * Real.sqrt H) :=
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hdist_nn (Real.sqrt_nonneg H))
      have h3 : 0 ≤ (L_fl + 1) * H := mul_nonneg (by linarith only [hL_fl]) hH_pos.le
      have hsum12 := add_le_add h1 (add_nonneg h2 h3)
      rw [add_zero] at hsum12
      exact hsum12.trans_eq (by ring)
    have hda_st_nn : 0 ≤ da_st + dist_v :=
      nonneg_of_mul_nonneg_right ((abs_nonneg (α_v - α)).trans hα_d) hL_s
    calc _ ≤ (L_s * (da_st + dist_v)) * (Real.sqrt (11 * (5 / 4 : ℝ)) * Real.sqrt H) :=
          mul_le_mul hα_d hsq_st (Real.sqrt_nonneg _) (mul_nonneg hL_s.le hda_st_nn)
      _ = L_s * Real.sqrt (11 * (5 / 4 : ℝ)) * ((da_st + dist_v) * Real.sqrt H) := by ring
      _ ≤ L_s * Real.sqrt (11 * (5 / 4 : ℝ)) *
            ((Real.sqrt (12 / 5 : ℝ) + L_fl + 1) * (H + dist_v * Real.sqrt H)) :=
          mul_le_mul_of_nonneg_left hsum_a (mul_nonneg hL_s.le (Real.sqrt_nonneg _))
      _ = _ := by ring
  rw [← mul_assoc] at ht1
  rw [← mul_assoc] at ht2
  refine weighted_triangle ht1 ht2 ht3 (by positivity) (by positivity) hH_pos.le
    (mul_nonneg hdist_nn (Real.sqrt_nonneg _)) ?_
  have hx : 0 ≤ (5 / 4 : ℝ) * (2 * L_h2 * Real.sqrt (12 / 5 : ℝ)) := by positivity
  linarith only [hx]

/-- Uniform bounds on `κ, ν` and pointwise root-speed expansion at `v` near `r_orb.v`. -/
theorem rootspeed_pointwise {p : Model} (ip : IncomingParams p) (ha : admissible p) :
    ∃ r_rs > (0 : ℝ), r_rs ≤ min ip.rp.V_red (min ip.rp.Z_red (min ip.rp.A_red ip.R_inc)) ∧
    ∃ C_rs > (0 : ℝ),
      ∀ (n : ℕ) {v : X} {r_orb : Contact},
        let g := buildChart ip.rp.fc n
        inside n g r_orb.v → g.height r_orb.v = 0 →
        ‖r_orb.v‖ < r_rs → ‖Q r_orb.v‖ < r_rs → |critical g r_orb| < r_rs →
        onLower p n g v → 0 < g.height v →
        ‖v‖ < r_rs → ‖Q v‖ < r_rs → |g.low v| < r_rs →
        let α := -fderiv ℝ (speed p n g (critical g r_orb)) r_orb.v (flat 1)
        let H := g.height v
        κ p n g r_orb ∈ Icc (5 / 16 : ℝ) (55 / 16) ∧
        α ∈ Icc (3 / 4 : ℝ) (5 / 4) ∧
        g.fold (Q v) - g.low v ≤ Real.sqrt ((12 / 5 : ℝ) * H) ∧
        |-deriv (fun b => speed p n g b v) (g.low v) - 2 * Real.sqrt (κ p n g r_orb * α * H)| ≤
          C_rs * (H + ‖v - r_orb.v‖ * Real.sqrt H) := by
  let rp := ip.rp; let fc := rp.fc; let gp := fc.fb.gp
  obtain ⟨r_h2, hr_h2, _, L_h2, hL_h2, hh2_lip⟩ := exists_hgt_d2_lip ip ha
  obtain ⟨r_s, hr_s, _, L_s, hL_s, _, _, _, _, _, _, hsp_ball⟩ := exists_speed_v1_ball ip ha
  obtain ⟨r_fl, hr_fl, _, L_fl, hL_fl, hfl_lip⟩ := chart_fold_lip_ball ip ha
  let C_f := rp.C_f
  have hC_f : 0 < C_f := by
    dsimp only [C_f]; rw [rp.hC_f_eq]; have := fc.fb.hC_a0_pos; have := fc.fb.hC_z_pos; positivity
  let r_rs := min (min rp.V_red (min rp.Z_red (min rp.A_red ip.R_inc)))
    (min (min (r_h2 / (C_f + 1)) r_fl) (r_s / (1 + C_f + 2 * fc.fb.C_z + gp.C_v + 2)))
  have hr_rs : 0 < r_rs := by
    have := rp.hV_red_pos; have := rp.hZ_red_pos; have := rp.hA_red_pos; have := ip.hR_inc_pos
    have := gp.hC_v_pos; have := fc.fb.hC_z_pos; positivity
  have hrr_V : r_rs ≤ rp.V_red := (min_le_left _ _).trans (min_le_left _ _)
  have hrr_Z : r_rs ≤ rp.Z_red := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrr_A : r_rs ≤ rp.A_red :=
    (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrr_h2_cf : r_rs * (C_f + 1) ≤ r_h2 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hrr_h2 : r_rs ≤ r_h2 := by nlinarith only [hr_rs, hC_f, hrr_h2_cf]
  have hrr_fl : r_rs ≤ r_fl := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrr_s : r_rs * (1 + C_f + 2 * fc.fb.C_z + gp.C_v + 2) ≤ r_s := by
    have h1 : r_rs ≤ r_s / (1 + C_f + 2 * fc.fb.C_z + gp.C_v + 2) :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact (le_div_iff₀ (by have := gp.hC_v_pos; have := fc.fb.hC_z_pos; positivity)).mp h1
  let C_rs : ℝ := (5 / 4 : ℝ) * (2 * L_h2 * (12 / 5 : ℝ) + 2 * L_h2 * Real.sqrt (12 / 5 : ℝ) +
      L_h2 * (L_fl + 1) * Real.sqrt (11 * (5 / 4 : ℝ))) +
    L_s * (Real.sqrt (12 / 5 : ℝ) + L_fl + 1) * Real.sqrt (11 * (5 / 4 : ℝ)) + 1
  refine ⟨r_rs, hr_rs, min_le_left _ _, C_rs, by positivity, ?_⟩
  intro n v r_orb g hrv_in hh0_st hrv_r hQv_r ha_st_r hon hH_pos hv_r hQv_v ha_v_r
  have hQp : ∀ w : X, proj n w = w → proj n (Q w) = Q w := fun w hwp => by
    ext j; simp only [proj_apply, Q_apply]
    by_cases hj : j = 0
    · simp [hj]
    · by_cases hm : n = 0 ∨ j < n
      · simp [hm, hj]
      · have h0 : w j = 0 := by rw [← hwp, proj_apply, ite_eq_right hm]
        simp [hm, hj, h0]
  have hQ0 : ∀ w : X, avg (Q w) = 0 := fun _ => by simp [Q, avg, flat_apply]
  have hU_s_fn : ∀ a : ℝ, ∀ w : X, |a| < r_rs → ‖w‖ < r_rs → ‖g.U a w‖ < r_s := fun a w ha' hw' => by
    have hv_R : ‖w‖ < gp.R_g := lt_of_lt_of_le (lt_of_lt_of_le hw' hrr_V)
      (by linarith only [rp.hV_red_le_Vc, fc.hV_eq, fc.fb.hV₀_pos, fc.fb.hV₀_le, gp.hV_le_R])
    have h1 : ‖g.U a w‖ ≤ |a| + gp.C_v * ‖w‖ := by
      change ‖flat a + graphFluct p fc.fb.hL gp n a w‖ ≤ _
      exact (norm_add_le _ _).trans (by
        rw [FoldExit.Spectral.norm_flat]
        exact add_le_add le_rfl ((norm_graphFluct_le_Q fc.fb.hL gp n a hv_R).trans
          (mul_le_mul_of_nonneg_left (norm_Q_le w) gp.hC_v_pos.le)))
    have hCz := fc.fb.hC_z_pos; have hCv := gp.hC_v_pos
    have h2 : (1 + gp.C_v) * r_rs < r_s := by nlinarith only [hr_rs, hC_f, hCz, hCv, hrr_s]
    have h1a := mul_le_mul_of_nonneg_left hw'.le hCv.le
    linarith only [h1, ha', h1a, h2]
  have hr_rs_le_s : r_rs ≤ r_s := by
    have hCz := fc.fb.hC_z_pos; have hCv := gp.hC_v_pos
    nlinarith only [hr_rs, hC_f, hCz, hCv, hrr_s]
  have hsp_st_eq : speed p n g (critical g r_orb) r_orb.v = 0 := by
    have hvf_eq : flat (g.hgt (g.fold (Q r_orb.v)) (Q r_orb.v)) + Q r_orb.v = r_orb.v := by
      have hav : avg r_orb.v = g.hgt (g.fold (Q r_orb.v)) (Q r_orb.v) := by
        change avg r_orb.v - g.hgt (g.fold (Q r_orb.v)) (Q r_orb.v) = 0 at hh0_st; linarith only [hh0_st]
      rw [← hav]; simp [Q]
    have ⟨_, _, hsp, _, _⟩ := fold_point_spec fc n (hQp _ hrv_in.1) (hQ0 _) hrv_in.2.2
    rw [hvf_eq] at hsp; exact hsp
  have hsp_pair := hsp_ball n (lt_of_lt_of_le ha_v_r hr_rs_le_s) (lt_of_lt_of_le ha_st_r hr_rs_le_s)
    (lt_of_lt_of_le hv_r hr_rs_le_s) (lt_of_lt_of_le hrv_r hr_rs_le_s)
    (hU_s_fn _ _ ha_v_r hv_r) (hU_s_fn _ _ ha_st_r hrv_r) hon.2.2.1 hsp_st_eq
  set α := -fderiv ℝ (speed p n g (critical g r_orb)) r_orb.v (flat 1)
  set α_v := -fderiv ℝ (speed p n g (g.low v)) v (flat 1)
  have hsp_st := hsp_ball n (lt_of_lt_of_le ha_st_r hr_rs_le_s) (lt_of_lt_of_le ha_st_r hr_rs_le_s)
    (lt_of_lt_of_le hrv_r hr_rs_le_s) (lt_of_lt_of_le hrv_r hr_rs_le_s)
    (hU_s_fn _ _ ha_st_r hrv_r) (hU_s_fn _ _ ha_st_r hrv_r) hsp_st_eq hsp_st_eq
  have hα_mem : α ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    have h1 := abs_le.mp hsp_st.1
    exact ⟨by dsimp only [α]; linarith only [h1.2], by dsimp only [α]; linarith only [h1.1]⟩
  have hαv_mem : α_v ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    have h1 := abs_le.mp hsp_pair.1
    exact ⟨by dsimp only [α_v]; linarith only [h1.2], by dsimp only [α_v]; linarith only [h1.1]⟩
  have hα_pos : 0 < α := by linarith only [hα_mem.1]
  have hαv_pos : 0 < α_v := by linarith only [hαv_mem.1]
  set h2_st := iteratedDeriv 2 (fun b => g.hgt b (Q r_orb.v)) (critical g r_orb)
  set h2_v := iteratedDeriv 2 (fun b => g.hgt b (Q v)) (g.fold (Q v))
  have hh2_st_I : h2_st ∈ Icc (5 / 6 : ℝ) (11 / 2) :=
    chart_hgt_d2 fc n (lt_of_lt_of_le (lt_of_lt_of_le ha_st_r hrr_A) rp.hA_red_le_Ac) hrv_in.2.2
  have hκ_eq : 2 * κ p n g r_orb = α * h2_st := two_kappa_eq_mul_hgt_d2 fc n r_orb hrv_in hh0_st
  have hκ_mem : κ p n g r_orb ∈ Icc (5 / 16 : ℝ) (55 / 16) := by
    have hm_lo := mul_le_mul hα_mem.1 hh2_st_I.1 (by norm_num : (0 : ℝ) ≤ 5 / 6) hα_pos.le
    have hm_hi := mul_le_mul hα_mem.2 hh2_st_I.2 (by linarith only [hh2_st_I.1]) (by norm_num : (0 : ℝ) ≤ 5 / 4)
    exact ⟨by linarith only [hκ_eq, hm_lo], by linarith only [hκ_eq, hm_hi]⟩
  have hch := chartOK_buildChart fc n (B := ⟨0, 0, 0, 0⟩) (by simpa using fc.hA_pos) fc.hV_pos
  have hmc_v := hch.2.2.2.2.2.1 (Q v) (hQp _ hon.1.1) (hQ0 _) hon.1.2.2
  set a_v := g.low v; set af_v := g.fold (Q v); set H := g.height v
  have haf_v_r : |af_v| < r_h2 := by
    have hfz := chart_fold_norm_le fc n hon.1.2.2
    rw [← rp.hC_f_eq] at hfz
    have h1 := mul_le_mul_of_nonneg_left hQv_v.le hC_f.le
    nlinarith only [hfz, h1, hQv_v, hC_f, hr_rs, hrr_h2_cf]
  have hdiff_h : g.hgt a_v (Q v) - g.hgt af_v (Q v) = H := by
    have h := (hch.2.2.2.2.2.2 v hon.1 a_v hon.2.1).2.1.mp hon.2.2.1
    change g.hgt a_v (Q v) - g.hgt af_v (Q v) = avg v - g.hgt af_v (Q v)
    linarith only [h]
  have hq_lo : (5 / 12 : ℝ) * (a_v - af_v) ^ 2 ≤ H := by
    have := (chart_hgt_quad fc n hon.2.1.le hon.1.2.2).1; rwa [hdiff_h] at this
  have hcd_v : ∀ t ∈ Icc a_v af_v, ContDiffAt ℝ 2 (fun s => g.hgt s (Q v)) t := fun t ht => by
    have htA : |t| < fc.A_c := abs_lt.mpr
      ⟨by have h1 := (abs_lt.mp (show |a_v| < fc.A_c from hon.2.1)).1
          have h2 := (abs_lt.mp (show |af_v| < fc.A_c from hmc_v.1)).1; linarith only [ht.1, h1, h2],
       by have h1 := (abs_lt.mp (show |a_v| < fc.A_c from hon.2.1)).2
          have h2 := (abs_lt.mp (show |af_v| < fc.A_c from hmc_v.1)).2; linarith only [ht.2, h1, h2]⟩
    exact (ContDiffAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun s : ℝ => (s, Q v)) t
      (chart_hgt_contDiffAt fc n (by linarith only [htA, fc.hA_eq, fc.fb.hA₀_pos]) hon.1.2.2)
      (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 5)
  have hda_le_raw : af_v - a_v ≤ Real.sqrt ((12 / 5 : ℝ) * H) := by
    have hsq : (af_v - a_v) ^ 2 ≤ (12 / 5 : ℝ) * H := by
      have : (a_v - af_v) ^ 2 = (af_v - a_v) ^ 2 := by ring
      linarith only [hq_lo, this]
    calc af_v - a_v = Real.sqrt ((af_v - a_v) ^ 2) := (Real.sqrt_sq (sub_nonneg.mpr hon.2.2.2.1)).symm
      _ ≤ Real.sqrt ((12 / 5 : ℝ) * H) := Real.sqrt_le_sqrt hsq
  set δ := L_h2 * (af_v - a_v)
  have hd2_cl : ∀ t ∈ Icc a_v af_v, |iteratedDeriv 2 (fun s => g.hgt s (Q v)) t - h2_v| ≤ δ := fun t ht => by
    have ht_r : |t| < r_h2 := abs_lt.mpr
      ⟨by have h1 := (abs_lt.mp (lt_of_lt_of_le ha_v_r hrr_h2)).1
          have h2 := (abs_lt.mp haf_v_r).1; linarith only [ht.1, h1, h2],
       by have h1 := (abs_lt.mp (lt_of_lt_of_le ha_v_r hrr_h2)).2
          have h2 := (abs_lt.mp haf_v_r).2; linarith only [ht.2, h1, h2]⟩
    have h := hh2_lip n ht_r haf_v_r (hQp _ hon.1.1) (hQ0 _) (lt_of_lt_of_le hQv_v hrr_h2)
      (hQp _ hon.1.1) (hQ0 _) (lt_of_lt_of_le hQv_v hrr_h2)
    simp only [sub_self, norm_zero, add_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hL_h2.le)
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith only [ht.1]
  have hh2_v_I := chart_hgt_d2 fc n hmc_v.1 hon.1.2.2
  have ⟨hd1_ap, _⟩ := fold_1d_deriv_approx hon.2.2.2.1 hH_pos hh2_v_I.1
    (mul_nonneg hL_h2.le (sub_nonneg.mpr hon.2.2.2.1)) hcd_v (chart_fold_d0 fc n hon.1.2.2)
    (by rw [hdiff_h]) hq_lo hd2_cl
  have hspd_eq : -deriv (fun b => speed p n g b v) a_v = α_v * (-deriv (fun b => g.hgt b (Q v)) a_v) := by
    rw [speed_deriv_a_eq fc n hon.2.1 hon.1 hon.2.2.1]; dsimp only [α_v]; ring
  refine ⟨hκ_mem, hα_mem, hda_le_raw, ?_⟩
  rw [hspd_eq, show 2 * Real.sqrt (κ p n g r_orb * α * H) = α * Real.sqrt (2 * h2_st * H) by
    have hκ_pos : 0 < κ p n g r_orb := by linarith only [hκ_mem.1]
    have h4 : 2 * Real.sqrt (κ p n g r_orb * α * H) = Real.sqrt (4 * (κ p n g r_orb * α * H)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt (4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have heq4 : 4 * (κ p n g r_orb * α * H) = α ^ 2 * (2 * h2_st * H) := by
      calc 4 * (κ p n g r_orb * α * H) = 2 * (2 * κ p n g r_orb) * α * H := by ring
        _ = 2 * (α * h2_st) * α * H := by rw [hκ_eq]
        _ = α ^ 2 * (2 * h2_st * H) := by ring
    rw [h4, heq4, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα_pos.le]]
  have hα_d : |α_v - α| ≤ L_s * (|a_v - critical g r_orb| + ‖v - r_orb.v‖) := by
    rw [show α_v - α = -(fderiv ℝ (speed p n g a_v) v (flat 1) -
      fderiv ℝ (speed p n g (critical g r_orb)) r_orb.v (flat 1)) by dsimp only [α_v, α]; ring, abs_neg]
    exact hsp_pair.2.2.2.2.1
  have hQ_d : ‖Q v - Q r_orb.v‖ ≤ ‖v - r_orb.v‖ := by
    rw [← QCLM_eq_Q, ← QCLM_eq_Q, ← map_sub, QCLM_eq_Q]; exact norm_Q_le _
  have haf_d : |af_v - critical g r_orb| ≤ L_fl * ‖v - r_orb.v‖ :=
    (hfl_lip n (hQp _ hon.1.1) (hQ0 _) (lt_of_lt_of_le hQv_v hrr_fl)
      (hQp _ hrv_in.1) (hQ0 _) (lt_of_lt_of_le hQv_r hrr_fl)).trans (mul_le_mul_of_nonneg_left hQ_d hL_fl.le)
  have hh2_d : |h2_v - h2_st| ≤ L_h2 * (L_fl + 1) * ‖v - r_orb.v‖ := by
    have h1 := hh2_lip n haf_v_r (lt_of_lt_of_le ha_st_r hrr_h2)
      (hQp _ hon.1.1) (hQ0 _) (lt_of_lt_of_le hQv_v hrr_h2)
      (hQp _ hrv_in.1) (hQ0 _) (lt_of_lt_of_le hQv_r hrr_h2)
    exact h1.trans ((mul_le_mul_of_nonneg_left (add_le_add haf_d hQ_d) hL_h2.le).trans_eq (by ring))
  have ha_d : |a_v - critical g r_orb| ≤ Real.sqrt ((12 / 5 : ℝ) * H) + L_fl * ‖v - r_orb.v‖ := by
    have h1 : |a_v - af_v| = af_v - a_v := by rw [abs_of_nonpos (sub_nonpos.mpr hon.2.2.2.1)]; ring
    have htri := abs_add_le (a_v - af_v) (af_v - critical g r_orb)
    rw [sub_add_sub_cancel, h1] at htri; linarith only [htri, hda_le_raw, haf_d]
  have hda_sq : (af_v - a_v) ^ 2 ≤ (12 / 5 : ℝ) * H := by
    have : (a_v - af_v) ^ 2 = (af_v - a_v) ^ 2 := by ring
    linarith only [hq_lo, this]
  exact rootspeed_pointwise_combine hαv_mem hh2_v_I hh2_st_I hH_pos
    hda_sq hd1_ap hh2_d hα_d ha_d (norm_nonneg _) hL_h2 hL_fl hL_s

private lemma rootspeed_Aa_err
    {Aa_v κ_v α ν_v r H dist_p dist_st M_Vred C_rs C_h K_h K_sq : ℝ}
    (hκ : κ_v ∈ Icc (5 / 16 : ℝ) (55 / 16))
    (hα : α ∈ Icc (3 / 4 : ℝ) (5 / 4))
    (hν : ν_v ∈ Icc (3 / 8 : ℝ) (55 / 24))
    (hr_pos : 0 < r) (hr_le_1 : r ≤ 1)
    (hH_pos : 0 < H) (hH_hi : H ≤ 3 * r)
    (hH_dStar : |H - (ν_v / α) * r| ≤ C_h * r ^ (3 / 2 : ℝ) + K_h * dist_p)
    (hdv_st : dist_st ≤ M_Vred * r + dist_p)
    (hdist_p_nn : 0 ≤ dist_p)
    (hM_Vred : 0 < M_Vred) (hC_rs : 0 < C_rs) (hC_h : 0 < C_h) (hK_h : 0 < K_h)
    (hK_sq_def : K_sq = 2 * ((55 / 16 : ℝ) * (5 / 4 : ℝ)) / Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ)))
    (hrs : |Aa_v - 2 * Real.sqrt (κ_v * α * H)| ≤ C_rs * (H + dist_st * Real.sqrt H)) :
    |Aa_v - 2 * Real.sqrt (κ_v * ν_v * r)| ≤
      (C_rs * (3 + (M_Vred + 1) * Real.sqrt 3) + K_sq * (C_h + K_h) + 1) *
        (r + dist_p / Real.sqrt r) := by
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hsr_le1 : Real.sqrt r ≤ 1 := (Real.sqrt_le_sqrt hr_le_1).trans_eq Real.sqrt_one
  set d := dist_p / Real.sqrt r
  have hd_nn : 0 ≤ d := div_nonneg hdist_p_nn hsr_pos.le
  have ht1 : |Aa_v - 2 * Real.sqrt (κ_v * α * H)| ≤
      C_rs * (3 + (M_Vred + 1) * Real.sqrt 3) * (r + d) := by
    have hsqH : Real.sqrt H ≤ Real.sqrt 3 * Real.sqrt r := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt hH_hi
    have hsr_r : r * Real.sqrt r ≤ r := by nlinarith only [hr_pos, hsr_le1]
    have hsr_div : dist_p * Real.sqrt r ≤ d := by
      rw [le_div_iff₀ hsr_pos, mul_assoc, Real.mul_self_sqrt hr_pos.le]
      exact mul_le_of_le_one_right hdist_p_nn hr_le_1
    have hlin : M_Vred * r + d ≤ (M_Vred + 1) * (r + d) := by
      have hMd : 0 ≤ M_Vred * d := mul_nonneg hM_Vred.le hd_nn
      linarith only [hMd, hr_pos]
    have hprod : dist_st * Real.sqrt H ≤ (M_Vred + 1) * Real.sqrt 3 * (r + d) := by
      calc dist_st * Real.sqrt H
          ≤ (M_Vred * r + dist_p) * (Real.sqrt 3 * Real.sqrt r) :=
            mul_le_mul hdv_st hsqH (Real.sqrt_nonneg _) (by positivity)
        _ = Real.sqrt 3 * (M_Vred * (r * Real.sqrt r) + dist_p * Real.sqrt r) := by ring
        _ ≤ Real.sqrt 3 * (M_Vred * r + d) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hsr_r hM_Vred.le) hsr_div) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt 3 * ((M_Vred + 1) * (r + d)) :=
            mul_le_mul_of_nonneg_left hlin (Real.sqrt_nonneg _)
        _ = (M_Vred + 1) * Real.sqrt 3 * (r + d) := by ring
    have hH' : H ≤ 3 * (r + d) := by linarith only [hH_hi, hd_nn]
    exact hrs.trans ((mul_le_mul_of_nonneg_left (add_le_add hH' hprod) hC_rs.le).trans_eq (by ring))
  have ht2 : |2 * Real.sqrt (κ_v * α * H) - 2 * Real.sqrt (κ_v * ν_v * r)| ≤
      K_sq * (C_h + K_h) * (r + d) := by
    have hκp : 0 < κ_v := by linarith only [hκ.1]
    have hαp : 0 < α := by linarith only [hα.1]
    have hνp : 0 < ν_v := by linarith only [hν.1]
    have hκαp : 0 < κ_v * α := mul_pos hκp hαp
    have hκν_lo : (5 / 16 : ℝ) * (3 / 8 : ℝ) ≤ κ_v * ν_v :=
      mul_le_mul hκ.1 hν.1 (by norm_num) hκp.le
    have hκα_hi : κ_v * α ≤ (55 / 16 : ℝ) * (5 / 4 : ℝ) :=
      mul_le_mul hκ.2 hα.2 hαp.le (by norm_num)
    have hden_pos : 0 < Real.sqrt (κ_v * α * H) + Real.sqrt (κ_v * ν_v * r) := by positivity
    have hfac : (Real.sqrt (κ_v * α * H) - Real.sqrt (κ_v * ν_v * r)) *
        (Real.sqrt (κ_v * α * H) + Real.sqrt (κ_v * ν_v * r)) =
        κ_v * α * (H - (ν_v / α) * r) := by
      have h1 : 0 ≤ κ_v * α * H := by positivity
      have h2 : 0 ≤ κ_v * ν_v * r := by positivity
      calc _ = (Real.sqrt (κ_v * α * H)) ^ 2 - (Real.sqrt (κ_v * ν_v * r)) ^ 2 := by ring
        _ = κ_v * α * H - κ_v * ν_v * r := by rw [Real.sq_sqrt h1, Real.sq_sqrt h2]
        _ = κ_v * α * (H - (ν_v / α) * r) := by field_simp [hαp.ne']
    have hsr_den : Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ)) * Real.sqrt r ≤
        Real.sqrt (κ_v * α * H) + Real.sqrt (κ_v * ν_v * r) := by
      rw [← Real.sqrt_mul (by norm_num) r]
      exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hκν_lo hr_pos.le)).trans
        (by linarith only [Real.sqrt_nonneg (κ_v * α * H)])
    have hmul : |Real.sqrt (κ_v * α * H) - Real.sqrt (κ_v * ν_v * r)| *
        (Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ)) * Real.sqrt r) ≤
        ((55 / 16 : ℝ) * (5 / 4 : ℝ)) * (C_h * r ^ (3 / 2 : ℝ) + K_h * dist_p) := by
      calc _ ≤ |Real.sqrt (κ_v * α * H) - Real.sqrt (κ_v * ν_v * r)| *
              (Real.sqrt (κ_v * α * H) + Real.sqrt (κ_v * ν_v * r)) :=
            mul_le_mul_of_nonneg_left hsr_den (abs_nonneg _)
        _ = |κ_v * α * (H - (ν_v / α) * r)| := by rw [← abs_of_pos hden_pos, ← abs_mul, hfac]
        _ = κ_v * α * |H - (ν_v / α) * r| := by rw [abs_mul, abs_of_pos hκαp]
        _ ≤ _ := mul_le_mul hκα_hi hH_dStar (abs_nonneg _) (by norm_num)
    have hr32 : r ^ (3 / 2 : ℝ) = r * Real.sqrt r := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hr_pos.le (by norm_num)]; norm_num
    have hdiv_r : (C_h * r ^ (3 / 2 : ℝ) + K_h * dist_p) / Real.sqrt r ≤ (C_h + K_h) * (r + d) := by
      rw [hr32, add_div, mul_div_assoc, mul_div_cancel_right₀ _ hsr_pos.ne', mul_div_assoc]
      have h1 : 0 ≤ C_h * d := mul_nonneg hC_h.le hd_nn
      have h2 : 0 ≤ K_h * r := mul_nonneg hK_h.le hr_pos.le
      linarith only [h1, h2]
    have hc0 : 0 < Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
    have h1 : |Real.sqrt (κ_v * α * H) - Real.sqrt (κ_v * ν_v * r)| ≤
        ((55 / 16 : ℝ) * (5 / 4 : ℝ) / Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ))) *
          ((C_h * r ^ (3 / 2 : ℝ) + K_h * dist_p) / Real.sqrt r) := by
      rw [div_mul_div_comm, le_div_iff₀ (mul_pos hc0 hsr_pos)]
      exact hmul
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hdiv_r (by positivity))
    have h2m := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
    rw [show 2 * Real.sqrt (κ_v * α * H) - 2 * Real.sqrt (κ_v * ν_v * r) =
        2 * (Real.sqrt (κ_v * α * H) - Real.sqrt (κ_v * ν_v * r)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h2m.trans_eq (by rw [hK_sq_def]; ring)
  have htri := abs_add_le (Aa_v - 2 * Real.sqrt (κ_v * α * H))
    (2 * Real.sqrt (κ_v * α * H) - 2 * Real.sqrt (κ_v * ν_v * r))
  rw [sub_add_sub_cancel] at htri
  linarith only [htri, ht1, ht2, hr_pos, hd_nn]

private lemma rootspeed_da_exp_combine
    {Aa_v N_v κ_v ν_v r dist_p err_ue c_A C_rc K_N : ℝ}
    (hκ : κ_v ∈ Icc (5 / 16 : ℝ) (55 / 16))
    (hν : ν_v ∈ Icc (3 / 8 : ℝ) (55 / 24))
    (hr_pos : 0 < r) (hr_le_1 : r ≤ 1)
    (hdist_p_nn : 0 ≤ dist_p) (herr_nn : 0 ≤ err_ue)
    (hc_A : 0 < c_A) (hC_rc : 0 < C_rc) (hK_N : 0 < K_N)
    (hcA_bd : c_A * Real.sqrt r ≤ Aa_v)
    (hAa_err : |Aa_v - 2 * Real.sqrt (κ_v * ν_v * r)| ≤ C_rc * (r + dist_p / Real.sqrt r))
    (hN_diff : |N_v - ν_v| ≤ K_N * (Real.sqrt r + dist_p / Real.sqrt r + err_ue)) :
    |N_v / Aa_v - Real.sqrt (ν_v / κ_v) / (2 * Real.sqrt r)| ≤
      (K_N / c_A + (55 / 24 : ℝ) * C_rc / (c_A * (2 * Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ)))) + 1) *
        (1 + dist_p / r ^ (3 / 2 : ℝ) + err_ue / Real.sqrt r) := by
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hsr_le1 : Real.sqrt r ≤ 1 := (Real.sqrt_le_sqrt hr_le_1).trans_eq Real.sqrt_one
  have hAa_p : 0 < Aa_v := lt_of_lt_of_le (mul_pos hc_A hsr_pos) hcA_bd
  have hκ_p : 0 < κ_v := by linarith only [hκ.1]
  have hν_p : 0 < ν_v := by linarith only [hν.1]
  have hlead_eq : Real.sqrt (ν_v / κ_v) / (2 * Real.sqrt r) = ν_v / (2 * Real.sqrt (κ_v * ν_v * r)) := by
    have hsq : Real.sqrt (κ_v * ν_v * r) = Real.sqrt κ_v * Real.sqrt ν_v * Real.sqrt r := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hκ_p.le]
    rw [hsq, Real.sqrt_div hν_p.le]
    have hsk := Real.sqrt_pos.mpr hκ_p
    have hsn := Real.sqrt_pos.mpr hν_p
    field_simp [hsk.ne', hsn.ne', hsr_pos.ne']
    rw [Real.sq_sqrt hν_p.le]
  have hdiff_eq : N_v / Aa_v - Real.sqrt (ν_v / κ_v) / (2 * Real.sqrt r) =
      (N_v - ν_v) / Aa_v +
      ν_v * ((2 * Real.sqrt (κ_v * ν_v * r) - Aa_v) / (Aa_v * (2 * Real.sqrt (κ_v * ν_v * r)))) := by
    rw [hlead_eq]
    have hden2 : 2 * Real.sqrt (κ_v * ν_v * r) ≠ 0 := by positivity
    field_simp [hAa_p.ne', hden2]; ring
  set rhs := 1 + dist_p / r ^ (3 / 2 : ℝ) + err_ue / Real.sqrt r
  have hrhs_nn : 0 ≤ rhs := by positivity
  have hq1 : |(N_v - ν_v) / Aa_v| ≤ (K_N / c_A) * rhs := by
    rw [abs_div, abs_of_pos hAa_p]
    have h1 : |N_v - ν_v| / Aa_v ≤ |N_v - ν_v| / (c_A * Real.sqrt r) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hc_A hsr_pos) hcA_bd
    have hr32 : r ^ (3 / 2 : ℝ) = Real.sqrt r * Real.sqrt r * Real.sqrt r := by
      rw [Real.mul_self_sqrt hr_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hr_pos.le (by norm_num)]; norm_num
    have hdiv : (Real.sqrt r + dist_p / Real.sqrt r + err_ue) / Real.sqrt r ≤ rhs := by
      dsimp only [rhs]
      rw [add_div, add_div, div_self hsr_pos.ne', div_div, hr32]
      have hle : dist_p / (Real.sqrt r * Real.sqrt r) ≤
          dist_p / (Real.sqrt r * Real.sqrt r * Real.sqrt r) := by
        refine div_le_div_of_nonneg_left hdist_p_nn (by positivity) ?_
        have hsr2_nn : 0 ≤ Real.sqrt r * Real.sqrt r := by positivity
        exact mul_le_of_le_one_right hsr2_nn hsr_le1
      linarith only [hle]
    exact h1.trans ((div_le_div_of_nonneg_right hN_diff (mul_pos hc_A hsr_pos).le).trans
      ((by rw [mul_div_mul_comm] : _ = (K_N / c_A) * _).le.trans
        (mul_le_mul_of_nonneg_left hdiv (by positivity))))
  have hq2 : |ν_v * ((2 * Real.sqrt (κ_v * ν_v * r) - Aa_v) / (Aa_v * (2 * Real.sqrt (κ_v * ν_v * r))))| ≤
      ((55 / 24 : ℝ) * C_rc / (c_A * (2 * Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ))))) * rhs := by
    have hc_den_p : 0 < c_A * (2 * Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ))) := by positivity
    have hden_lo : c_A * (2 * Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ))) * r ≤
        Aa_v * (2 * Real.sqrt (κ_v * ν_v * r)) := by
      have hm := mul_le_mul hκ.1 hν.1 (by norm_num) hκ_p.le
      have hmr := mul_le_mul_of_nonneg_right hm hr_pos.le
      have h2s : 2 * Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ)) * Real.sqrt r ≤
          2 * Real.sqrt (κ_v * ν_v * r) := by
        rw [mul_assoc, ← Real.sqrt_mul (by norm_num)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmr) (by norm_num)
      calc c_A * (2 * Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ))) * r
          = c_A * (2 * Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ))) * (Real.sqrt r * Real.sqrt r) := by
              rw [Real.mul_self_sqrt hr_pos.le]
        _ = (c_A * Real.sqrt r) * (2 * Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ)) * Real.sqrt r) := by ring
        _ ≤ Aa_v * (2 * Real.sqrt (κ_v * ν_v * r)) := mul_le_mul hcA_bd h2s (by positivity) hAa_p.le
    have hden_p : 0 < c_A * (2 * Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ))) * r := mul_pos hc_den_p hr_pos
    have hnum_nn : 0 ≤ C_rc * (r + dist_p / Real.sqrt r) := by positivity
    rw [abs_mul, abs_of_pos hν_p, abs_div, abs_of_pos (mul_pos hAa_p (by positivity)), abs_sub_comm]
    have h1 := div_le_div₀ hnum_nn hAa_err hden_p hden_lo
    have hr32 : r ^ (3 / 2 : ℝ) = Real.sqrt r * r := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hr_pos.le (by norm_num)]; norm_num
    have hdiv : (r + dist_p / Real.sqrt r) / r ≤ rhs := by
      dsimp only [rhs]
      rw [add_div, div_self hr_pos.ne', div_div, ← hr32]
      have : 0 ≤ err_ue / Real.sqrt r := by positivity
      linarith only [this]
    calc _ ≤ (55 / 24 : ℝ) * (C_rc * (r + dist_p / Real.sqrt r) /
            (c_A * (2 * Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ))) * r)) :=
          mul_le_mul hν.2 h1 (by positivity) (by norm_num)
      _ = ((55 / 24 : ℝ) * C_rc / (c_A * (2 * Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ))))) *
            ((r + dist_p / Real.sqrt r) / r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiv (by positivity)
  rw [hdiff_eq]
  have htri := abs_add_le ((N_v - ν_v) / Aa_v)
    (ν_v * ((2 * Real.sqrt (κ_v * ν_v * r) - Aa_v) / (Aa_v * (2 * Real.sqrt (κ_v * ν_v * r)))))
  linarith only [htri, hq1, hq2, hrhs_nn]

/-- Coupled and reduced root-speed asymptotics (eq. 4.18), purely in `X` + `invQCLM`. -/
theorem rootspeed_coupled {p : Model} (ip : IncomingParams p) (ha : admissible p) :
    ∃ r_rc > (0 : ℝ), r_rc ≤ min ip.rp.V_red (min ip.rp.Z_red (min ip.rp.A_red ip.R_inc)) ∧
    ∃ b_rc > (0 : ℝ), b_rc ≤ ip.rp.b_max ∧
      ∀ b ∈ Ioo 0 b_rc,
        ∃ C_rc > (0 : ℝ), ∃ C_da > (0 : ℝ), ∃ C_da2 > (0 : ℝ),
        ∃ c_A > (0 : ℝ), ∃ M_Vred > (0 : ℝ), ∃ C_invQ > (0 : ℝ), ∃ C_h > (0 : ℝ),
        ∃ δ_v > (0 : ℝ),
          ∀ (n : ℕ) {v₀ : X} {r_orb : Contact},
            let g := buildChart ip.rp.fc n
            reduced p n g r_orb v₀ →
            b / 2 ≤ r_orb.T → r_orb.T ≤ 2 * b →
            ‖v₀‖ < ip.rp.V_red →
            (∀ θ ∈ Icc 0 r_orb.T,
              onLower p n g (r_orb.path θ) ∧
              ‖r_orb.path θ‖ < r_rc ∧
              ‖Q (r_orb.path θ)‖ < r_rc ∧
              |g.low (r_orb.path θ)| < r_rc) →
            proj n r_orb.V = r_orb.V →
            κ p n g r_orb ∈ Icc (5 / 16 : ℝ) (55 / 16) ∧
            ν p n g r_orb ∈ Icc (3 / 8 : ℝ) (55 / 24) ∧
            (∀ θ ∈ Ico (b / 4) r_orb.T,
              let r := r_orb.T - θ
              ∀ {e : ℝ} {u v V_slow : X},
                e ∈ Icc 0 ip.e_safe → ‖u‖ < ip.R_inc →
                onLower p n g v → ‖v‖ < r_rc → ‖Q v‖ < r_rc → |g.low v| < r_rc →
                ‖v - r_orb.path θ‖ ≤ δ_v * r →
                proj n V_slow = V_slow → lap p v (V_slow - G p n e u v) →
                (1 / 8 : ℝ) * r ≤ g.height v ∧ g.height v ≤ 3 * r ∧
                c_A * Real.sqrt r ≤ -deriv (fun s => speed p n g s v) (g.low v) ∧
                |-deriv (fun s => speed p n g s v) (g.low v) -
                    2 * Real.sqrt (κ p n g r_orb * ν p n g r_orb * r)| ≤
                  C_rc * (r + ‖v - r_orb.path θ‖ / Real.sqrt r) ∧
                |fderiv ℝ g.low v V_slow| ≤ C_da / Real.sqrt r ∧
                |fderiv ℝ g.low v V_slow - Real.sqrt (ν p n g r_orb / κ p n g r_orb) / (2 * Real.sqrt r)| ≤
                  C_da2 * (1 + ‖v - r_orb.path θ‖ / r ^ (3 / 2 : ℝ) +
                    (‖u - g.lower v‖ + e) / Real.sqrt r)) := by
  let rp := ip.rp; let fc := rp.fc; let gp := fc.fb.gp
  obtain ⟨r_root, hr_root, _, b_root, hb_root, hb_root_le, hred_str⟩ :=
    reduced_path_strong_and_height ip ha
  obtain ⟨r_rs, hr_rs, _, C_rs, hC_rs, hrs_pt⟩ := rootspeed_pointwise ip ha
  obtain ⟨r_s, hr_s, hr_s_le, L_s, hL_s, _, _, M_Av, hM_Av, L_Av, hL_Av, hsp_ball⟩ :=
    exists_speed_v1_ball ip ha
  obtain ⟨r_fl, hr_fl, _, L_fl, hL_fl, hfl_lip⟩ := chart_fold_lip_ball ip ha
  let C_f := rp.C_f
  have hC_f : 0 < C_f := by
    dsimp only [C_f]; rw [rp.hC_f_eq]; have := fc.fb.hC_a0_pos; have := fc.fb.hC_z_pos; positivity
  let r_rc := min (min r_root r_rs) (min r_fl (r_s / (1 + C_f + 2 * fc.fb.C_z + gp.C_v + 2)))
  have hr_rc : 0 < r_rc := by
    have := gp.hC_v_pos; have := fc.fb.hC_z_pos; positivity
  have hrc_root : r_rc ≤ r_root := (min_le_left _ _).trans (min_le_left _ _)
  have hrc_rs : r_rc ≤ r_rs := (min_le_left _ _).trans (min_le_right _ _)
  have hrc_fl : r_rc ≤ r_fl := (min_le_right _ _).trans (min_le_left _ _)
  have hrc_s_mul : r_rc * (1 + C_f + 2 * fc.fb.C_z + gp.C_v + 2) ≤ r_s :=
    (le_div_iff₀ (by have := gp.hC_v_pos; have := fc.fb.hC_z_pos; positivity)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  let r_rc2 := min r_rc (min rp.V_red (min rp.Z_red (min rp.A_red ip.R_inc)))
  have hr_rc2 : 0 < r_rc2 :=
    lt_min hr_rc (lt_min rp.hV_red_pos (lt_min rp.hZ_red_pos (lt_min rp.hA_red_pos ip.hR_inc_pos)))
  have hr2_rc : r_rc2 ≤ r_rc := min_le_left _ _
  have hr2_V : r_rc2 ≤ rp.V_red := (min_le_right _ _).trans (min_le_left _ _)
  have hr2_Z : r_rc2 ≤ rp.Z_red := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr2_A : r_rc2 ≤ rp.A_red :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr2_R : r_rc2 ≤ ip.R_inc :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let b_rc := min b_root (1 / 2)
  have hb_rc : 0 < b_rc := lt_min hb_root (by norm_num)
  refine ⟨r_rc2, hr_rc2, min_le_right _ _, b_rc, hb_rc, (min_le_left _ _).trans hb_root_le, ?_⟩
  intro b hb
  have hb_pos : 0 < b := hb.1
  have hb_lt_12 : b < 1 / 2 := lt_of_lt_of_le hb.2 (min_le_right _ _)
  obtain ⟨M_Vred, hM_Vred, C_invQ, hC_invQ, C_h, hC_h, hstrong⟩ :=
    hred_str b ⟨hb.1, lt_of_lt_of_le hb.2 (min_le_left _ _)⟩
  have hC_slow_L_pos : 0 < rp.C_slow_L := by
    rw [rp.hC_slow_L_eq]; have := rp.hL_G_ge; have := gp.hC_v_pos; have := fc.fb.hC_z_pos; positivity
  have hC_slow_H_pos : 0 < rp.C_slow_H := by
    rw [rp.hC_slow_H_eq]; have := rp.hL_G_ge; have := gp.hC_v_pos; have := fc.fb.hC_z_pos; positivity
  let K_h : ℝ := 1 + 2 * fc.fb.C_z
  have hK_h : 0 < K_h := by have := fc.fb.hC_z_pos; positivity
  let δ_v : ℝ := 1 / (8 * K_h)
  have hδ_v : 0 < δ_v := by positivity
  let c_A : ℝ := (5 / 12 : ℝ) * Real.sqrt (1 / 22)
  have hc_A : 0 < c_A := by positivity
  let K_sq : ℝ := 2 * ((55 / 16 : ℝ) * (5 / 4 : ℝ)) / Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ))
  have hK_sq : 0 < K_sq := by positivity
  let C_rc : ℝ := C_rs * (3 + (M_Vred + 1) * Real.sqrt 3) + K_sq * (C_h + K_h) + 1
  have hC_rc : 0 < C_rc := by positivity
  let K_G : ℝ := ip.L_G_e * ip.R_inc + ip.C_Ge * ip.e_safe + 1
  have hK_G : 0 < K_G := by
    have := ip.hL_G_e_ge; have := ip.hR_inc_pos; have := ip.hC_Ge_pos; have := ip.he_safe_pos; positivity
  let C_da : ℝ := M_Av * (ip.R_inc + K_G) / c_A + 1
  have hC_da : 0 < C_da := by have := hM_Av; have := ip.hR_inc_pos; positivity
  let K_V : ℝ := M_Vred + ip.C_Ge + ip.L_G_e + rp.C_slow_L * Real.sqrt 8 + rp.C_slow_H * Real.sqrt M_Vred + 1
  have hK_V : 0 < K_V := by
    have := ip.hC_Ge_pos; have := ip.hL_G_e_ge; positivity
  let K_av : ℝ := Real.sqrt (36 / 5 : ℝ) + (L_fl + 1) * (M_Vred + 1)
  have hK_av : 0 < K_av := by positivity
  let K_N : ℝ := M_Av * K_V + L_Av * K_av * M_Vred + 1
  have hK_N : 0 < K_N := by positivity
  let C_da2 : ℝ := K_N / c_A + (55 / 24 : ℝ) * C_rc / (c_A * (2 * Real.sqrt ((5 / 16 : ℝ) * (3 / 8 : ℝ)))) + 1
  have hC_da2 : 0 < C_da2 := by positivity
  refine ⟨C_rc, hC_rc, C_da, hC_da, C_da2, hC_da2, c_A, hc_A, M_Vred, hM_Vred, C_invQ, hC_invQ, C_h, hC_h, δ_v, hδ_v, ?_⟩
  intro n v₀ r_orb g hred hTb_lo hTb_hi hv₀ hbox hVp
  have hbox_root : ∀ θ ∈ Icc 0 r_orb.T,
      onLower p n g (r_orb.path θ) ∧ ‖r_orb.path θ‖ < r_root ∧ ‖Q (r_orb.path θ)‖ < r_root ∧ |g.low (r_orb.path θ)| < r_root :=
    fun θ hθ => let h := hbox θ hθ
      ⟨h.1, lt_of_lt_of_le h.2.1 (hr2_rc.trans hrc_root),
       lt_of_lt_of_le h.2.2.1 (hr2_rc.trans hrc_root), lt_of_lt_of_le h.2.2.2 (hr2_rc.trans hrc_root)⟩
  obtain ⟨hα_mem, hdStar_mem, V_red, hV_red_T, hVred_spec⟩ := hstrong n hred hTb_lo hTb_hi hv₀ hbox_root hVp
  set α := -fderiv ℝ (speed p n g (critical g r_orb)) r_orb.v (flat 1)
  set κ_v := κ p n g r_orb
  set ν_v := ν p n g r_orb
  have hT_mem : r_orb.T ∈ Icc 0 r_orb.T := ⟨hred.1.le, le_rfl⟩
  have hrv_in : inside n g r_orb.v := (hbox r_orb.T hT_mem).1.1
  have hrv_r : ‖r_orb.v‖ < r_rc2 := (hbox r_orb.T hT_mem).2.1
  have hQv_st_r : ‖Q r_orb.v‖ < r_rc2 := (hbox r_orb.T hT_mem).2.2.1
  have ha_st_r : |critical g r_orb| < r_rc2 := by
    have hlo_eq : g.low r_orb.v = critical g r_orb := (hbox r_orb.T hT_mem).1.2.2.2.2.2.1 hred.2.2.2.2.2.1
    rw [← hlo_eq]; exact (hbox r_orb.T hT_mem).2.2.2
  change α ∈ Icc (3 / 4 : ℝ) (5 / 4) at hα_mem
  change ν_v / α ∈ Icc (1 / 2 : ℝ) (11 / 6) at hdStar_mem
  have hν_eq : ν_v = α * (ν_v / α) := by
    have hα_p : 0 < α := by linarith only [hα_mem.1]
    field_simp [hα_p.ne']
  have hν_mem : ν_v ∈ Icc (3 / 8 : ℝ) (55 / 24) :=
    ⟨by have hm := mul_le_mul hα_mem.1 hdStar_mem.1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith only [hα_mem.1])
        linarith only [hν_eq, hm],
     by have hm := mul_le_mul hα_mem.2 hdStar_mem.2 (by linarith only [hdStar_mem.1]) (by norm_num : (0 : ℝ) ≤ 5 / 4)
        linarith only [hν_eq, hm]⟩
  have hκ_mem : κ_v ∈ Icc (5 / 16 : ℝ) (55 / 16) := by
    have h2 := two_kappa_eq_mul_hgt_d2 fc n r_orb hrv_in hred.2.2.2.2.2.1
    change 2 * κ_v = α * _ at h2
    have hd2 : iteratedDeriv 2 (fun a' => (buildChart fc n).hgt a' (Q r_orb.v)) (critical g r_orb) ∈ Icc (5 / 6 : ℝ) (11 / 2) :=
      chart_hgt_d2 fc n (lt_of_lt_of_le (lt_of_lt_of_le ha_st_r hr2_A) rp.hA_red_le_Ac) hrv_in.2.2
    exact ⟨by have hm := mul_le_mul hα_mem.1 hd2.1 (by norm_num : (0 : ℝ) ≤ 5 / 6) (by linarith only [hα_mem.1])
              linarith only [h2, hm],
           by have hm := mul_le_mul hα_mem.2 hd2.2 (by linarith only [hd2.1]) (by norm_num : (0 : ℝ) ≤ 5 / 4)
              linarith only [h2, hm]⟩
  refine ⟨hκ_mem, hν_mem, ?_⟩
  intro θ hθ r
  have hr_pos : 0 < r := sub_pos.mpr hθ.2
  have hr_le_1 : r ≤ 1 := by linarith only [hθ.1, hTb_hi, hb_lt_12, hb_pos]
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hθ_cc : θ ∈ Icc (b / 4) r_orb.T := ⟨hθ.1, hθ.2.le⟩
  have hθ_T : θ ∈ Icc 0 r_orb.T := ⟨by linarith only [hθ.1, hb_pos], hθ.2.le⟩
  obtain ⟨_, _, _, _, hpath_dv, _, hh_red_diff, hh_red_lo, hh_red_hi⟩ := hVred_spec θ hθ_cc
  intro e u v V_slow he hu hon hv_r hQv_r ha_r hdv_p hVsp hlap_v
  set H := g.height v
  have hH_diff_p : |H - g.height (r_orb.path θ)| ≤ K_h * ‖v - r_orb.path θ‖ :=
    height_lip fc n hon.1.2.2 (hbox θ hθ_T).1.1.2.2
  have hH_err_r : |H - g.height (r_orb.path θ)| ≤ (1 / 8 : ℝ) * r := by
    calc _ ≤ K_h * (δ_v * r) := hH_diff_p.trans (mul_le_mul_of_nonneg_left hdv_p hK_h.le)
      _ = (1 / 8 : ℝ) * r := by dsimp only [δ_v]; field_simp [hK_h.ne']
  have hH_lo : (1 / 8 : ℝ) * r ≤ H := by
    change (1 / 4 : ℝ) * r ≤ g.height (r_orb.path θ) at hh_red_lo
    linarith only [hh_red_lo, (abs_le.mp hH_err_r).1]
  have hH_hi : H ≤ 3 * r := by
    change g.height (r_orb.path θ) ≤ 2 * r at hh_red_hi
    linarith only [hh_red_hi, (abs_le.mp hH_err_r).2, hr_pos]
  have hH_pos : 0 < H := by linarith only [hH_lo, hr_pos]
  have ⟨_, _, hda_fold, hrs⟩ := hrs_pt n hrv_in hred.2.2.2.2.2.1
    (lt_of_lt_of_le hrv_r (hr2_rc.trans hrc_rs)) (lt_of_lt_of_le hQv_st_r (hr2_rc.trans hrc_rs))
    (lt_of_lt_of_le ha_st_r (hr2_rc.trans hrc_rs)) hon hH_pos
    (lt_of_lt_of_le hv_r (hr2_rc.trans hrc_rs)) (lt_of_lt_of_le hQv_r (hr2_rc.trans hrc_rs))
    (lt_of_lt_of_le ha_r (hr2_rc.trans hrc_rs))
  have hcA_bd : c_A * Real.sqrt r ≤ -deriv (fun s => speed p n g s v) (g.low v) := by
    have h1 := (speed_deriv_a_lower_bounds fc n hon).1
    have hsq : Real.sqrt (1 / 22) * Real.sqrt r ≤ Real.sqrt (4 / 11) * Real.sqrt H := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 22),
          ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 11)]
      exact Real.sqrt_le_sqrt (by linarith only [hH_lo])
    have hmul := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 5 / 12)
    have hlhs : c_A * Real.sqrt r ≤ (5 / 12 : ℝ) * (Real.sqrt (4 / 11) * Real.sqrt H) := by
      dsimp only [c_A]; linarith only [hmul]
    exact hlhs.trans (by linarith only [h1])
  have hH_dStar : |H - (ν_v / α) * r| ≤ C_h * r ^ (3 / 2 : ℝ) + K_h * ‖v - r_orb.path θ‖ := by
    have htri := abs_add_le (H - g.height (r_orb.path θ)) (g.height (r_orb.path θ) - (ν_v / α) * r)
    rw [sub_add_sub_cancel] at htri; linarith only [htri, hH_diff_p, hh_red_diff]
  have hdv_st : ‖v - r_orb.v‖ ≤ M_Vred * r + ‖v - r_orb.path θ‖ := by
    have htri := norm_add_le (v - r_orb.path θ) (r_orb.path θ - r_orb.v)
    rw [sub_add_sub_cancel] at htri; linarith only [htri, hpath_dv]
  have hAa_err : |-deriv (fun s => speed p n g s v) (g.low v) - 2 * Real.sqrt (κ_v * ν_v * r)| ≤
      C_rc * (r + ‖v - r_orb.path θ‖ / Real.sqrt r) :=
    rootspeed_Aa_err hκ_mem hα_mem hν_mem hr_pos hr_le_1 hH_pos hH_hi
      hH_dStar hdv_st (norm_nonneg _) hM_Vred hC_rs hC_h hK_h rfl hrs
  have hda_eq : fderiv ℝ g.low v V_slow =
      AvNeg1 fc n (g.low v) v (invQCLM p V_slow) / (-deriv (fun s => speed p n g s v) (g.low v)) := by
    have h1 := fderiv_low_eq fc n hon hH_pos hVsp
    have ha_gp : |g.low v| < gp.A_g := lt_of_lt_of_le (lt_of_lt_of_le (show |g.low v| < fc.A_c from hon.2.1)
      (by linarith only [fc.hA_eq, fc.fb.hA₀_pos])) fc.fb.hA₀_le
    have hv_gp : ‖v‖ < gp.V_g := lt_of_lt_of_le (lt_of_lt_of_le (show ‖v‖ < fc.V_c from hon.1.2.1)
      (by linarith only [fc.hV_eq, fc.fb.hV₀_pos])) fc.fb.hV₀_le
    rw [h1, AvNeg1_invQ_eq_fderiv_speed fc n ha_gp hv_gp hon.2.2.1 hVsp]; ring
  have hU_s_fn : ∀ a : ℝ, ∀ w : X, |a| < r_rc2 → ‖w‖ < r_rc2 → ‖g.U a w‖ < r_s := fun a w ha' hw' => by
    have hv_R : ‖w‖ < gp.R_g := lt_of_lt_of_le (lt_of_lt_of_le hw' hr2_V)
      (by linarith only [rp.hV_red_le_Vc, fc.hV_eq, fc.fb.hV₀_pos, fc.fb.hV₀_le, gp.hV_le_R])
    have h1 : ‖g.U a w‖ ≤ |a| + gp.C_v * ‖w‖ := by
      change ‖flat a + graphFluct p fc.fb.hL gp n a w‖ ≤ _
      exact (norm_add_le _ _).trans (by
        rw [FoldExit.Spectral.norm_flat]
        exact add_le_add le_rfl ((norm_graphFluct_le_Q fc.fb.hL gp n a hv_R).trans
          (mul_le_mul_of_nonneg_left (norm_Q_le w) gp.hC_v_pos.le)))
    have hCz := fc.fb.hC_z_pos; have hCv := gp.hC_v_pos
    have h2 : (1 + gp.C_v) * r_rc2 < r_s := by nlinarith only [hr_rc2, hr2_rc, hC_f, hCz, hCv, hrc_s_mul]
    have h1a := mul_le_mul_of_nonneg_left hw'.le hCv.le
    linarith only [h1, ha', h1a, h2]
  have hrc_s : r_rc2 ≤ r_s := by
    have hCz := fc.fb.hC_z_pos; have hCv := gp.hC_v_pos
    nlinarith only [hr_rc2, hr2_rc, hC_f, hCz, hCv, hrc_s_mul]
  have hsp_st_eq : speed p n g (critical g r_orb) r_orb.v = 0 := by
    have hh0_st : g.height r_orb.v = 0 := hred.2.2.2.2.2.1
    have hvf_eq : flat (g.hgt (g.fold (Q r_orb.v)) (Q r_orb.v)) + Q r_orb.v = r_orb.v := by
      have hav : avg r_orb.v = g.hgt (g.fold (Q r_orb.v)) (Q r_orb.v) := by
        change avg r_orb.v - g.hgt (g.fold (Q r_orb.v)) (Q r_orb.v) = 0 at hh0_st
        linarith only [hh0_st]
      rw [← hav]; simp [Q]
    have hQp : proj n (Q r_orb.v) = Q r_orb.v := by
      ext j; simp only [proj_apply, Q_apply]
      by_cases hj : j = 0
      · simp [hj]
      · by_cases hm : n = 0 ∨ j < n
        · simp [hm, hj]
        · have h0 : r_orb.v j = 0 := by rw [← hrv_in.1, proj_apply, ite_eq_right hm]
          simp [hm, hj, h0]
    have ⟨_, _, hsp, _, _⟩ := fold_point_spec fc n hQp (by simp [Q, avg, flat_apply]) hrv_in.2.2
    rw [hvf_eq] at hsp; exact hsp
  have hsp_pair := hsp_ball n (lt_of_lt_of_le ha_r hrc_s) (lt_of_lt_of_le ha_st_r hrc_s)
    (lt_of_lt_of_le hv_r hrc_s) (lt_of_lt_of_le hrv_r hrc_s)
    (hU_s_fn _ _ ha_r hv_r) (hU_s_fn _ _ ha_st_r hrv_r) hon.2.2.1 hsp_st_eq
  have hda_coarse : |fderiv ℝ g.low v V_slow| ≤ C_da / Real.sqrt r := by
    rw [hda_eq, abs_div, abs_of_pos (lt_of_lt_of_le (mul_pos hc_A hsr_pos) hcA_bd)]
    have hG_bd : ‖G p n e u v‖ ≤ K_G := by
      have h0e : (0 : ℝ) ∈ Icc 0 ip.e_safe := ⟨le_rfl, ip.he_safe_pos.le⟩
      have h0n : ‖(0 : X)‖ < ip.R_inc := by simpa using ip.hR_inc_pos
      have hG0 : G p n 0 0 0 = flat (-1) := by
        have hq : Q (G p n 0 0 0) = 0 := by simpa only [flat_zero] using Q_G_flat_eq_zero fc.fb.hL n 0 0
        have hav : avg (G p n 0 0 0) = -1 := by simp [G, avg, flat_apply, proj_apply, Q_apply]
        ext j; by_cases hj : j = 0
        · subst hj; simpa [avg, flat_apply] using hav
        · have := congrArg (fun w : X => w j) hq; simpa [Q_apply, flat_apply, hj] using this
      have h1 := ip.hG_e_lip n e he u v hu (lt_of_lt_of_le hv_r hr2_R)
      have h2 := ip.hG_lip n 0 h0e u v 0 0 hu (lt_of_lt_of_le hv_r hr2_R) h0n h0n
      rw [sub_zero, sub_zero] at h2
      have hdec : G p n e u v = (G p n e u v - G p n 0 u v) + (G p n 0 u v - G p n 0 0 0) + G p n 0 0 0 := by abel
      have htri := (congrArg norm hdec).le.trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
      have hG0n : ‖G p n 0 0 0‖ = 1 := by rw [hG0, FoldExit.Spectral.norm_flat, abs_neg, abs_one]
      have hmax : max ‖u‖ ‖v‖ ≤ ip.R_inc := max_le hu.le (lt_of_lt_of_le hv_r hr2_R).le
      have h2' := h2.trans (mul_le_mul_of_nonneg_left hmax (by linarith only [ip.hL_G_e_ge]))
      dsimp only [K_G]; nlinarith only [htri, h1, h2', hG0n, he.2, ip.hC_Ge_pos]
    have hinvV_bd : ‖invQCLM p V_slow‖ ≤ ip.R_inc + K_G := by
      have h1 := invQCLM_of_lap hlap_v; rw [map_sub] at h1
      have heq : invQCLM p V_slow = lapToNeg1 p v + invQCLM p (G p n e u v) := by
        have : invQCLM p V_slow = invQCLM p V_slow - invQCLM p (G p n e u v) + invQCLM p (G p n e u v) := by abel
        rw [this, h1]
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_lapToNeg1_le p v).trans (lt_of_lt_of_le hv_r hr2_R).le)
        ((norm_invQCLM_le p _).trans hG_bd))
    have hN_bd : |AvNeg1 fc n (g.low v) v (invQCLM p V_slow)| ≤ M_Av * (ip.R_inc + K_G) :=
      ((AvNeg1 fc n _ _).le_opNorm _).trans (mul_le_mul hsp_pair.2.2.1 hinvV_bd (norm_nonneg _) hM_Av.le)
    calc _ ≤ (M_Av * (ip.R_inc + K_G)) / (c_A * Real.sqrt r) :=
          div_le_div₀ (mul_nonneg hM_Av.le (add_nonneg ip.hR_inc_pos.le hK_G.le))
            hN_bd (mul_pos hc_A hsr_pos) hcA_bd
      _ = (M_Av * (ip.R_inc + K_G) / c_A) / Real.sqrt r := by rw [div_div]
      _ ≤ C_da / Real.sqrt r := div_le_div_of_nonneg_right (by dsimp only [C_da]; linarith) hsr_pos.le
  have hda_exp : |fderiv ℝ g.low v V_slow - Real.sqrt (ν_v / κ_v) / (2 * Real.sqrt r)| ≤
      C_da2 * (1 + ‖v - r_orb.path θ‖ / r ^ (3 / 2 : ℝ) + (‖u - g.lower v‖ + e) / Real.sqrt r) := by
    set N_v := AvNeg1 fc n (g.low v) v (invQCLM p V_slow)
    have hν_Av : ν_v = AvNeg1 fc n (critical g r_orb) r_orb.v (invQCLM p r_orb.V) := by
      have ha_gp : |critical g r_orb| < gp.A_g := lt_of_lt_of_le
        (lt_of_lt_of_le (lt_of_lt_of_le ha_st_r hr2_A) rp.hA_red_le_Ac)
        (by linarith only [fc.hA_eq, fc.fb.hA₀_pos, fc.fb.hA₀_le])
      have hv_gp : ‖r_orb.v‖ < gp.V_g := lt_of_lt_of_le
        (lt_of_lt_of_le (lt_of_lt_of_le hrv_r hr2_V) rp.hV_red_le_Vc)
        (by linarith only [fc.hV_eq, fc.fb.hV₀_pos, fc.fb.hV₀_le, gp.hV_le_R])
      exact (AvNeg1_invQ_eq_fderiv_speed fc n ha_gp hv_gp hsp_st_eq hVp).symm
    have hinvV_diff : ‖invQCLM p (V_slow - r_orb.V)‖ ≤
        K_V * (Real.sqrt r + ‖v - r_orb.path θ‖ / Real.sqrt r + (‖u - g.lower v‖ + e)) := by
      have hlap_d : lap p (v - r_orb.v) ((V_slow - r_orb.V) - (G p n e u v - slow p n g r_orb.v)) := fun j => by
        have e1 := hlap_v j; have e2 := hred.2.2.2.2.2.2.1 j
        simp only [lp.coeFn_sub, Pi.sub_apply] at e1 e2 ⊢; linarith only [e1, e2]
      have h1 := invQCLM_of_lap hlap_d; rw [map_sub] at h1
      have heq : invQCLM p (V_slow - r_orb.V) = lapToNeg1 p (v - r_orb.v) +
          invQCLM p (G p n e u v - slow p n g r_orb.v) := by
        have : invQCLM p (V_slow - r_orb.V) = invQCLM p (V_slow - r_orb.V) -
            invQCLM p (G p n e u v - slow p n g r_orb.v) +
            invQCLM p (G p n e u v - slow p n g r_orb.v) := by abel
        rw [this, h1]
      have hG_sp : G p n e u v - slow p n g r_orb.v =
          (G p n e u v - G p n 0 u v) + (G p n 0 u v - slow p n g v) +
          (slow p n g v - slow p n g (r_orb.path θ)) +
          (slow p n g (r_orb.path θ) - slow p n g r_orb.v) := by abel
      have hg1 : ‖G p n e u v - G p n 0 u v‖ ≤ ip.C_Ge * e :=
        ip.hG_e_lip n e he u v hu (lt_of_lt_of_le hv_r hr2_R)
      have hg2 : ‖G p n 0 u v - slow p n g v‖ ≤ ip.L_G_e * ‖u - g.lower v‖ := by
        have hU_lt : ‖g.lower v‖ < ip.R_inc := by
          have hv_R : ‖v‖ < gp.R_g := lt_of_lt_of_le (lt_of_lt_of_le hv_r hr2_V)
            (by linarith only [rp.hV_red_le_Vc, fc.hV_eq, fc.fb.hV₀_pos, fc.fb.hV₀_le, gp.hV_le_R])
          have h1' : ‖g.lower v‖ ≤ |g.low v| + gp.C_v * ‖v‖ := by
            change ‖flat (g.low v) + graphFluct p fc.fb.hL gp n (g.low v) v‖ ≤ _
            exact (norm_add_le _ _).trans (by
              rw [FoldExit.Spectral.norm_flat]
              exact add_le_add le_rfl ((norm_graphFluct_le_Q fc.fb.hL gp n (g.low v) hv_R).trans
                (mul_le_mul_of_nonneg_left (norm_Q_le v) gp.hC_v_pos.le)))
          have hCz := fc.fb.hC_z_pos; have hCv := gp.hC_v_pos
          have h2' : (1 + gp.C_v) * r_rc2 < r_s := by nlinarith only [hr_rc2, hr2_rc, hC_f, hCz, hCv, hrc_s_mul]
          have h1a := mul_le_mul_of_nonneg_left hv_r.le hCv.le
          exact lt_of_lt_of_le (by linarith only [h1', ha_r, h1a, h2'] : ‖g.lower v‖ < r_s)
            (hr_s_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
        have h := ip.hG_lip n 0 ⟨le_rfl, ip.he_safe_pos.le⟩ u v (g.lower v) v hu
          (lt_of_lt_of_le hv_r hr2_R) hU_lt (lt_of_lt_of_le hv_r hr2_R)
        change ‖G p n 0 u v - G p n 0 (g.lower v) v‖ ≤ _
        simpa only [sub_self, norm_zero, max_eq_left (norm_nonneg _)] using h
      have hg3 : ‖slow p n g v - slow p n g (r_orb.path θ)‖ ≤
          rp.C_slow_L * Real.sqrt 8 * (‖v - r_orb.path θ‖ / Real.sqrt r) := by
        have h := slow_lipschitz_away rp n (ε := r / 8) (by positivity) (by linarith only [hr_le_1]) hon
          (hbox θ hθ_T).1
          (lt_of_lt_of_le hv_r hr2_V) (lt_of_lt_of_le (hbox θ hθ_T).2.1 hr2_V)
          (lt_of_lt_of_le hQv_r hr2_Z) (lt_of_lt_of_le (hbox θ hθ_T).2.2.1 hr2_Z)
          (lt_of_lt_of_le ha_r hr2_A) (lt_of_lt_of_le (hbox θ hθ_T).2.2.2 hr2_A)
          (by change (1 / 8 : ℝ) * r ≤ g.height v at hH_lo; linarith only [hH_lo])
          (by change (1 / 4 : ℝ) * r ≤ g.height (r_orb.path θ) at hh_red_lo; linarith only [hh_red_lo, hr_pos])
        refine h.trans_eq ?_
        rw [Real.sqrt_div hr_pos.le]; field_simp [hsr_pos.ne']
      have hg4 : ‖slow p n g (r_orb.path θ) - slow p n g r_orb.v‖ ≤
          rp.C_slow_H * Real.sqrt M_Vred * Real.sqrt r := by
        have h := slow_holder_half rp n (hbox θ hθ_T).1 (hbox r_orb.T hT_mem).1
          (lt_of_lt_of_le (hbox θ hθ_T).2.1 hr2_V) (lt_of_lt_of_le hrv_r hr2_V)
          (lt_of_lt_of_le (hbox θ hθ_T).2.2.1 hr2_Z) (lt_of_lt_of_le hQv_st_r hr2_Z)
          (lt_of_lt_of_le (hbox θ hθ_T).2.2.2 hr2_A) (lt_of_lt_of_le (hbox r_orb.T hT_mem).2.2.2 hr2_A)
        exact h.trans (mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt hpath_dv).trans_eq (Real.sqrt_mul hM_Vred.le r)) hC_slow_H_pos.le |>.trans_eq (by ring))
      have hdv_r : ‖v - r_orb.v‖ ≤ M_Vred * Real.sqrt r + ‖v - r_orb.path θ‖ / Real.sqrt r := by
        have htri := norm_add_le (v - r_orb.path θ) (r_orb.path θ - r_orb.v)
        rw [sub_add_sub_cancel] at htri
        have h1' : r ≤ Real.sqrt r := by
          calc r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr_pos.le).symm
            _ ≤ 1 * Real.sqrt r := mul_le_mul_of_nonneg_right
                ((Real.sqrt_le_sqrt hr_le_1).trans_eq Real.sqrt_one) hsr_pos.le
            _ = Real.sqrt r := one_mul _
        have h2' : ‖v - r_orb.path θ‖ ≤ ‖v - r_orb.path θ‖ / Real.sqrt r := by
          rw [le_div_iff₀ hsr_pos]
          exact mul_le_of_le_one_right (norm_nonneg _) ((Real.sqrt_le_sqrt hr_le_1).trans_eq Real.sqrt_one)
        nlinarith only [htri, hpath_dv, h1', h2', hM_Vred]
      rw [heq]
      have hsum_G : ‖invQCLM p (G p n e u v - slow p n g r_orb.v)‖ ≤
          ip.C_Ge * e + ip.L_G_e * ‖u - g.lower v‖ +
          rp.C_slow_L * Real.sqrt 8 * (‖v - r_orb.path θ‖ / Real.sqrt r) +
          rp.C_slow_H * Real.sqrt M_Vred * Real.sqrt r :=
        (norm_invQCLM_le p _).trans (hG_sp ▸ ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add hg1 hg2)) hg3)) hg4)))
      have hlap_bd := (norm_lapToNeg1_le p _).trans hdv_r
      have htot := (norm_add_le _ _).trans (add_le_add hlap_bd hsum_G)
      have hcL_nn : 0 ≤ rp.C_slow_L * Real.sqrt 8 := mul_nonneg hC_slow_L_pos.le (Real.sqrt_nonneg 8)
      have hcH_nn : 0 ≤ rp.C_slow_H * Real.sqrt M_Vred := mul_nonneg hC_slow_H_pos.le (Real.sqrt_nonneg M_Vred)
      have hLGe_nn : 0 ≤ ip.L_G_e := by linarith only [ip.hL_G_e_ge]
      have hCGe_nn : 0 ≤ ip.C_Ge := ip.hC_Ge_pos.le
      have hk1 : M_Vred + rp.C_slow_H * Real.sqrt M_Vred ≤ K_V := by dsimp only [K_V]; linarith only [hCGe_nn, hLGe_nn, hcL_nn]
      have hk2 : 1 + rp.C_slow_L * Real.sqrt 8 ≤ K_V := by dsimp only [K_V]; linarith only [hM_Vred, hCGe_nn, hLGe_nn, hcH_nn]
      have hk3 : ip.L_G_e ≤ K_V := by dsimp only [K_V]; linarith only [hM_Vred, hCGe_nn, hcL_nn, hcH_nn]
      have hk4 : ip.C_Ge ≤ K_V := by dsimp only [K_V]; linarith only [hM_Vred, hLGe_nn, hcL_nn, hcH_nn]
      have hm1 := mul_le_mul_of_nonneg_right hk1 hsr_pos.le
      have hm2 := mul_le_mul_of_nonneg_right hk2 (by positivity : 0 ≤ ‖v - r_orb.path θ‖ / Real.sqrt r)
      have hm3 := mul_le_mul_of_nonneg_right hk3 (norm_nonneg (u - g.lower v))
      have hm4 := mul_le_mul_of_nonneg_right hk4 he.1
      linarith only [htot, hm1, hm2, hm3, hm4]
    have hN_diff : |N_v - ν_v| ≤
        K_N * (Real.sqrt r + ‖v - r_orb.path θ‖ / Real.sqrt r + (‖u - g.lower v‖ + e)) := by
      have hsp_N : N_v - ν_v = AvNeg1 fc n (g.low v) v (invQCLM p (V_slow - r_orb.V)) +
          (AvNeg1 fc n (g.low v) v - AvNeg1 fc n (critical g r_orb) r_orb.v) (invQCLM p r_orb.V) := by
        dsimp only [N_v]; rw [hν_Av, map_sub, map_sub, sub_apply]; ring
      have ht1 : |AvNeg1 fc n (g.low v) v (invQCLM p (V_slow - r_orb.V))| ≤
          M_Av * K_V * (Real.sqrt r + ‖v - r_orb.path θ‖ / Real.sqrt r + (‖u - g.lower v‖ + e)) :=
        ((AvNeg1 fc n _ _).le_opNorm _).trans
          ((mul_le_mul hsp_pair.2.2.1 hinvV_diff (norm_nonneg _) hM_Av.le).trans_eq (by ring))
      have hVr_bd : ‖invQCLM p r_orb.V‖ ≤ M_Vred := by
        have hmem : r_orb.T ∈ Icc (b / 4) r_orb.T := ⟨by linarith only [hTb_lo, hb_pos], le_rfl⟩
        exact (norm_invQCLM_le p _).trans (by rw [← hV_red_T]; exact (hVred_spec r_orb.T hmem).2.2.2.1)
      have ha_diff : |g.low v - critical g r_orb| + ‖v - r_orb.v‖ ≤
          K_av * (Real.sqrt r + ‖v - r_orb.path θ‖ / Real.sqrt r) := by
        have hQ : ‖Q v - Q r_orb.v‖ ≤ ‖v - r_orb.v‖ := by
          rw [← QCLM_eq_Q, ← QCLM_eq_Q, ← map_sub, QCLM_eq_Q]; exact norm_Q_le _
        have hQp_v : proj n (Q v) = Q v := by
          ext j; simp only [proj_apply, Q_apply]
          by_cases hj : j = 0; · simp [hj]
          · by_cases hm : n = 0 ∨ j < n; · simp [hm, hj]
            · simp [hm, hj, show v j = 0 by rw [← hon.1.1, proj_apply, ite_eq_right hm]]
        have hQp_st : proj n (Q r_orb.v) = Q r_orb.v := by
          ext j; simp only [proj_apply, Q_apply]
          by_cases hj : j = 0; · simp [hj]
          · by_cases hm : n = 0 ∨ j < n; · simp [hm, hj]
            · simp [hm, hj, show r_orb.v j = 0 by rw [← hrv_in.1, proj_apply, ite_eq_right hm]]
        have hfl_d := (hfl_lip n hQp_v (by simp [Q, avg, flat_apply]) (lt_of_lt_of_le hQv_r (hr2_rc.trans hrc_fl))
          hQp_st (by simp [Q, avg, flat_apply]) (lt_of_lt_of_le hQv_st_r (hr2_rc.trans hrc_fl))).trans
          (mul_le_mul_of_nonneg_left hQ hL_fl.le)
        have h1 : |g.low v - g.fold (Q v)| ≤ Real.sqrt (36 / 5 : ℝ) * Real.sqrt r := by
          rw [abs_of_nonpos (sub_nonpos.mpr hon.2.2.2.1), neg_sub]
          refine hda_fold.trans ((Real.sqrt_le_sqrt (by linarith only [hH_hi] : (12 / 5 : ℝ) * H ≤ 36 / 5 * r)).trans_eq ?_)
          rw [Real.sqrt_mul (by norm_num)]
        have hdv_r : ‖v - r_orb.v‖ ≤ M_Vred * Real.sqrt r + ‖v - r_orb.path θ‖ / Real.sqrt r := by
          have htri := norm_add_le (v - r_orb.path θ) (r_orb.path θ - r_orb.v)
          rw [sub_add_sub_cancel] at htri
          have h1' : r ≤ Real.sqrt r := by
            calc r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr_pos.le).symm
              _ ≤ 1 * Real.sqrt r := mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hr_le_1).trans_eq Real.sqrt_one) hsr_pos.le
              _ = Real.sqrt r := one_mul _
          have h2' : ‖v - r_orb.path θ‖ ≤ ‖v - r_orb.path θ‖ / Real.sqrt r := by
            rw [le_div_iff₀ hsr_pos]
            exact mul_le_of_le_one_right (norm_nonneg _) ((Real.sqrt_le_sqrt hr_le_1).trans_eq Real.sqrt_one)
          nlinarith only [htri, hpath_dv, h1', h2', hM_Vred]
        have htri := abs_add_le (g.low v - g.fold (Q v)) (g.fold (Q v) - critical g r_orb)
        rw [sub_add_sub_cancel] at htri
        have hstep : |g.low v - critical g r_orb| + ‖v - r_orb.v‖ ≤
            Real.sqrt (36 / 5 : ℝ) * Real.sqrt r + (L_fl + 1) * ‖v - r_orb.v‖ := by
          have hfl_d' : |g.fold (Q v) - critical g r_orb| ≤ L_fl * ‖v - r_orb.v‖ := hfl_d
          linarith only [htri, h1, hfl_d']
        have hmul_dv := mul_le_mul_of_nonneg_left hdv_r (by linarith only [hL_fl] : 0 ≤ L_fl + 1)
        have hka1 : Real.sqrt (36 / 5 : ℝ) + (L_fl + 1) * M_Vred ≤ K_av := by
          dsimp only [K_av]; linarith only [hL_fl]
        have hka2 : L_fl + 1 ≤ K_av := by
          dsimp only [K_av]
          have hLM : 0 ≤ (L_fl + 1) * M_Vred := mul_nonneg (by linarith only [hL_fl]) hM_Vred.le
          linarith only [Real.sqrt_nonneg (36 / 5 : ℝ), hLM]
        have hm1 := mul_le_mul_of_nonneg_right hka1 hsr_pos.le
        have hm2 := mul_le_mul_of_nonneg_right hka2 (by positivity : 0 ≤ ‖v - r_orb.path θ‖ / Real.sqrt r)
        linarith only [hstep, hmul_dv, hm1, hm2]
      have ht2 : |(AvNeg1 fc n (g.low v) v - AvNeg1 fc n (critical g r_orb) r_orb.v) (invQCLM p r_orb.V)| ≤
          L_Av * K_av * M_Vred * (Real.sqrt r + ‖v - r_orb.path θ‖ / Real.sqrt r + (‖u - g.lower v‖ + e)) := by
        have h1 : |(AvNeg1 fc n (g.low v) v - AvNeg1 fc n (critical g r_orb) r_orb.v) (invQCLM p r_orb.V)| ≤
            L_Av * (|g.low v - critical g r_orb| + ‖v - r_orb.v‖) * M_Vred :=
          ((AvNeg1 fc n _ _ - AvNeg1 fc n _ _).le_opNorm _).trans
            (mul_le_mul hsp_pair.2.2.2.1 hVr_bd (norm_nonneg _)
              (mul_nonneg hL_Av.le (add_nonneg (abs_nonneg _) (norm_nonneg _))))
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_diff hL_Av.le) hM_Vred.le
        have h3 : 0 ≤ L_Av * K_av * M_Vred * (‖u - g.lower v‖ + e) :=
          mul_nonneg (mul_nonneg (mul_nonneg hL_Av.le hK_av.le) hM_Vred.le) (add_nonneg (norm_nonneg _) he.1)
        linarith only [h1, h2, h3]
      rw [hsp_N]; refine (abs_add_le _ _).trans ?_
      have htot_nn : 0 ≤ Real.sqrt r + ‖v - r_orb.path θ‖ / Real.sqrt r + (‖u - g.lower v‖ + e) :=
        add_nonneg (add_nonneg hsr_pos.le (div_nonneg (norm_nonneg _) hsr_pos.le)) (add_nonneg (norm_nonneg _) he.1)
      dsimp only [K_N]
      linarith only [ht1, ht2, htot_nn]
    rw [hda_eq]
    exact rootspeed_da_exp_combine hκ_mem hν_mem hr_pos hr_le_1
      (norm_nonneg _) (add_nonneg (norm_nonneg _) he.1) hc_A hC_rc hK_N hcA_bd hAa_err hN_diff
  exact ⟨hH_lo, hH_hi, hcA_bd, hAa_err, hda_coarse, hda_exp⟩

end FoldExit.Incoming
