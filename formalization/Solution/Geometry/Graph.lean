module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.Bridge
public import Solution.PDE.Mild
public import Solution.Geometry.CutoffNemytskii
public import Solution.Geometry.LyapunovPerron

@[expose] public section

/-! # Rank-Uniform Center-Unstable Graph (Lemma 3.1, Part I)

Constructs `graphU p hL gp n a v = flat a + graphFluct p hL gp n a v` on a uniform box
`|a| < gp.A_g, ‖v‖ < gp.V_g` independent of rank `n : ℕ` (including PDE `n = 0`), and proves:
- `avg_graphFluct`, `avg_graphU`, `proj_graphFluct`, `proj_graphU`, `graphFluct_flat`
- `contDiffOn_histFix_five`, `contDiffAt_graphFluct_five`, `contDiffAt_graphU_five`
- Uniform Lipschitz bounds `graphFluct_lipschitz_a` (`≤ 1/4`), `norm_deriv_graphFluct_a_le`,
  `graphFluct_lipschitz_v` (`≤ gp.C_v`), `norm_graphFluct_le_Q`, `norm_graphU_lt`, `safe_graphU`
- Local equilibrium characterization `eq_graphU_of_equil`
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff BoundedContinuousFunction

namespace FoldExit.Geometry

open FoldExit.Spectral FoldExit.PDE

/-! ### 1. Rank-uniform parameters -/

structure GraphParams (p : Model) where
  R_g : ℝ
  C₁ : ℝ
  η₀ : ℝ
  ηmax : ℝ
  A_g : ℝ
  V_g : ℝ
  C_v : ℝ
  hR_pos : 0 < R_g
  hC₁_pos : 0 < C₁
  hη₀_pos : 0 < η₀
  hη_range : (nlWeight 5 : ℝ) * η₀ ≤ ηmax
  hηmax_eq : ηmax = μ p 1 / 2
  hA_pos : 0 < A_g
  hV_pos : 0 < V_g
  hV_le_R : V_g ≤ R_g
  hC_v_pos : 0 < C_v
  hC_v_eq : C_v = 2 * (max (1 + ηmax⁻¹) (μ p 1)⁻¹ + max η₀⁻¹ (μ p 1 - ηmax)⁻¹ * C₁ * R_g)
  hA_eq : A_g = R_g / 4
  hV_le_ctrl : V_g ≤ R_g / (4 * (C_v + 1))
  hK_small : max η₀⁻¹ (μ p 1 - ηmax)⁻¹ * (2 * C₁ * R_g) ≤ 1 / 2
  hLip_a_small : (8 * C₁ / μ p 1) * R_g ≤ 1 / 4
  hDu_small : 2 * C₁ * R_g ≤ μ p 1 / 4
  hsafe : ∀ u v : X, ‖u‖ < 3 * R_g → ‖v‖ < R_g → safe p 0 u v
  hcut_smooth : ∀ n : ℕ, ScaleSmoothOn 5 (univ ×ˢ Metric.ball (0 : X) R_g) (cutoffNonlin p R_g n)
  hcut_Du : ∀ n : ℕ, ∀ u v : X, ‖v‖ < R_g →
    ‖fderiv ℝ (fun u' => cutoffNonlin p R_g n (u', v)) u‖ ≤ C₁ * R_g
  hcut_Dv : ∀ n : ℕ, ∀ u v : X, ‖v‖ < R_g →
    ‖fderiv ℝ (fun v' => cutoffNonlin p R_g n (u, v')) v‖ ≤ C₁ * R_g
  hcut_eq : ∀ n : ℕ, ∀ u v : X, ‖u‖ ≤ R_g → ‖v‖ < R_g →
    cutoffNonlin p R_g n (u, v) = F p n 0 u v + proj n v

def buildGraphParams {p : Model} (ha : admissible p) : GraphParams p := by
  have hL : 0 < p.L := ha.1
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hex := exists_cutoff_radius ha
  let R_max := Classical.choose hex
  have hR_spec := Classical.choose_spec hex
  have hR_max : 0 < R_max := hR_spec.1
  let C₁ := Classical.choose hR_spec.2
  have hC₁_spec := Classical.choose_spec hR_spec.2
  have hC₁ : 0 < C₁ := hC₁_spec.1
  let ηmax := μ p 1 / 2
  let η₀ := μ p 1 / (2 * ((nlWeight 5 : ℝ) + 1))
  have hη₀_pos : 0 < η₀ := by positivity
  have hη_range : (nlWeight 5 : ℝ) * η₀ ≤ ηmax := by
    change (nlWeight 5 : ℝ) * (μ p 1 / (2 * ((nlWeight 5 : ℝ) + 1))) ≤ μ p 1 / 2
    have hd : 0 < (nlWeight 5 : ℝ) + 1 := by positivity
    have heq : (nlWeight 5 : ℝ) * (μ p 1 / (2 * ((nlWeight 5 : ℝ) + 1))) =
        ((nlWeight 5 : ℝ) / ((nlWeight 5 : ℝ) + 1)) * (μ p 1 / 2) := by
      field_simp [hd.ne']
    rw [heq]
    have hfrac : (nlWeight 5 : ℝ) / ((nlWeight 5 : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hd]; linarith
    nlinarith
  let C_K := max η₀⁻¹ (μ p 1 - ηmax)⁻¹
  have hCK_pos : 0 < C_K := lt_of_lt_of_le (inv_pos.mpr hη₀_pos) (le_max_left _ _)
  let R_g := min R_max (min (1 / (4 * C_K * C₁)) (μ p 1 / (32 * C₁)))
  have hR_pos : 0 < R_g := lt_min hR_max (lt_min (by positivity) (by positivity))
  have hR_le_max : R_g ≤ R_max := min_le_left _ _
  have hR_K : R_g ≤ 1 / (4 * C_K * C₁) := (min_le_right _ _).trans (min_le_left _ _)
  have hR_L : R_g ≤ μ p 1 / (32 * C₁) := (min_le_right _ _).trans (min_le_right _ _)
  have hK_small : C_K * (2 * C₁ * R_g) ≤ 1 / 2 := by
    calc C_K * (2 * C₁ * R_g) ≤ C_K * (2 * C₁ * (1 / (4 * C_K * C₁))) := by gcongr
      _ = 1 / 2 := by field_simp [hCK_pos.ne', hC₁.ne']; ring
  have hLip_a : (8 * C₁ / μ p 1) * R_g ≤ 1 / 4 := by
    calc (8 * C₁ / μ p 1) * R_g ≤ (8 * C₁ / μ p 1) * (μ p 1 / (32 * C₁)) := by gcongr
      _ = 1 / 4 := by field_simp [hμ1.ne', hC₁.ne']; ring
  have hDu_s : 2 * C₁ * R_g ≤ μ p 1 / 4 := by
    calc 2 * C₁ * R_g ≤ 2 * C₁ * (μ p 1 / (32 * C₁)) := by gcongr
      _ = μ p 1 / 16 := by field_simp [hC₁.ne']; ring
      _ ≤ μ p 1 / 4 := by linarith
  let C_v := 2 * (max (1 + ηmax⁻¹) (μ p 1)⁻¹ + C_K * C₁ * R_g)
  have hηmax_pos : 0 < ηmax := by change 0 < μ p 1 / 2; positivity
  have hC_v_pos : 0 < C_v := by positivity
  let A_g := R_g / 4
  let V_g := min (R_g / 2) (R_g / (4 * (C_v + 1)))
  have hprop := hC₁_spec.2 R_g ⟨hR_pos, hR_le_max⟩ R_g ⟨hR_pos, le_rfl⟩
  exact
    { R_g := R_g, C₁ := C₁, η₀ := η₀, ηmax := ηmax, A_g := A_g, V_g := V_g, C_v := C_v
      hR_pos := hR_pos, hC₁_pos := hC₁, hη₀_pos := hη₀_pos, hη_range := hη_range, hηmax_eq := rfl
      hA_pos := by positivity, hV_pos := lt_min (by positivity) (by positivity)
      hV_le_R := (min_le_left _ _).trans (by linarith)
      hC_v_pos := hC_v_pos, hC_v_eq := rfl, hA_eq := rfl
      hV_le_ctrl := min_le_right _ _
      hK_small := hK_small, hLip_a_small := hLip_a, hDu_small := hDu_s
      hsafe := hprop.1, hcut_smooth := hprop.2.1, hcut_Du := hprop.2.2.1
      hcut_Dv := hprop.2.2.2.1, hcut_eq := hprop.2.2.2.2 }

/-! ### 2. `flatCLM`, `combCLM`, and history nonlinearity -/

def coordCLM (j : ℕ) : X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => u j
      map_add' := fun u v => rfl
      map_smul' := fun r u => rfl }
    1 fun u => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact lp.norm_apply_le_norm (by simp) u j

@[simp] lemma coordCLM_apply (j : ℕ) (u : X) : coordCLM j u = u j := rfl

lemma norm_flat (c : ℝ) : ‖flat c‖ = |c| := by
  have hle : ‖flat c‖ ≤ |c| := by
    refine lp.norm_le_of_forall_sum_le (by simp) (abs_nonneg c) fun s => ?_
    calc ∑ i ∈ s, ‖flat c i‖ ^ (2 : ℝ)
        ≤ ∑ i ∈ s ∪ {0}, ‖flat c i‖ ^ (2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => by positivity
      _ = |c| ^ (2 : ℝ) := by
          rw [Finset.sum_eq_single 0]
          · simp [flat_apply]
          · intro j _ hj; simp [flat_apply, hj]
          · intro h0; exact (h0 (Finset.mem_union_right _ (Finset.mem_singleton_self 0))).elim
  have hge : |c| ≤ ‖flat c‖ := by
    have := lp.norm_apply_le_norm (by simp : (2 : ENNReal) ≠ 0) (flat c) 0
    simpa [flat_apply] using this
  exact le_antisymm hle hge

def flatCLM : ℝ →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := flat
      map_add' := flat_add
      map_smul' := fun r c => by simpa [smul_eq_mul] using flat_smul r c }
    1 fun c => by simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, norm_flat, Real.norm_eq_abs]; exact le_rfl

lemma flatCLM_apply (c : ℝ) : flatCLM c = flat c := rfl

lemma norm_flatCLM_le : ‖flatCLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

def combCLM : (ℝ × X) →L[ℝ] X :=
  flatCLM.comp (ContinuousLinearMap.fst ℝ ℝ X) + ContinuousLinearMap.snd ℝ ℝ X

lemma combCLM_apply (z : ℝ × X) : combCLM z = flat z.1 + z.2 := rfl

lemma norm_combCLM_le : ‖combCLM‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => by
    rw [combCLM_apply]
    calc ‖flat z.1 + z.2‖ ≤ ‖flat z.1‖ + ‖z.2‖ := norm_add_le _ _
      _ = |z.1| + ‖z.2‖ := by rw [norm_flat]
      _ ≤ ‖z‖ + ‖z‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * ‖z‖ := by ring

def histNonlin (p : Model) (gp : GraphParams p) (n : ℕ) (zq : (ℝ × X) × (ℝ × X)) : X :=
  cutoffNonlin p gp.R_g n (combCLM zq.1, zq.2.2)

lemma histNonlin_smooth {p : Model} (gp : GraphParams p) (n : ℕ) :
    ScaleSmoothOn 5 (univ ×ˢ (univ ×ˢ Metric.ball (0 : X) gp.R_g)) (histNonlin p gp n) := by
  let L : ((ℝ × X) × (ℝ × X)) →L[ℝ] (X × X) :=
    (combCLM.comp (ContinuousLinearMap.fst ℝ (ℝ × X) (ℝ × X))).prod
      ((ContinuousLinearMap.snd ℝ ℝ X).comp (ContinuousLinearMap.snd ℝ (ℝ × X) (ℝ × X)))
  exact (gp.hcut_smooth n).comp_clm_left L
    (isOpen_univ.prod (isOpen_univ.prod Metric.isOpen_ball))
    (isOpen_univ.prod Metric.isOpen_ball) fun _ hzq => ⟨trivial, hzq.2.2⟩

lemma compHistP_histNonlin_eval {p : Model} (gp : GraphParams p) (n : ℕ)
    {α β : ℝ} (hβ : 0 ≤ β) (w : Hist (ℝ × X)) {q : ℝ × X} (hq : ‖q.2‖ < gp.R_g) (t : Iic (0 : ℝ)) :
    compHistP α β (histNonlin p gp n) (w, q) t =
      Real.exp (β * t.val) • histNonlin p gp n (Real.exp (-α * t.val) • w t, q) := by
  obtain ⟨M₀, hM₀, hbd⟩ := (histNonlin_smooth gp n).of_zero_bound
  exact compHistP_eval_U (isOpen_univ.prod Metric.isOpen_ball)
    (histNonlin_smooth gp n).contDiffOn_one.continuousOn hbd hM₀ hβ
    ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hq⟩ t

lemma histNonlin_lip_z {p : Model} (gp : GraphParams p) (n : ℕ)
    {z₁ z₂ : ℝ × X} {q : ℝ × X} (hq : ‖q.2‖ < gp.R_g) :
    ‖histNonlin p gp n (z₁, q) - histNonlin p gp n (z₂, q)‖ ≤ (2 * gp.C₁ * gp.R_g) * ‖z₁ - z₂‖ := by
  have hCR : 0 ≤ gp.C₁ * gp.R_g := mul_nonneg gp.hC₁_pos.le gp.hR_pos.le
  have hdiff : ∀ u : X, DifferentiableAt ℝ (fun u' => cutoffNonlin p gp.R_g n (u', q.2)) u := fun u =>
    DifferentiableAt.comp (g := cutoffNonlin p gp.R_g n) (f := fun u' => (u', q.2)) u
      (((gp.hcut_smooth n).contDiffOn_one.differentiableOn one_ne_zero (u, q.2)
        ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hq⟩).differentiableAt
        ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
          ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hq⟩))
      ((hasFDerivAt_id u).prodMk (hasFDerivAt_const q.2 u)).differentiableAt
  have hlip_u := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => hdiff u) (fun u _ => gp.hcut_Du n u q.2 hq) (mem_univ (combCLM z₂)) (mem_univ (combCLM z₁))
  calc ‖histNonlin p gp n (z₁, q) - histNonlin p gp n (z₂, q)‖
      ≤ (gp.C₁ * gp.R_g) * ‖combCLM z₁ - combCLM z₂‖ := hlip_u
    _ = (gp.C₁ * gp.R_g) * ‖combCLM (z₁ - z₂)‖ := by rw [← map_sub]
    _ ≤ (gp.C₁ * gp.R_g) * (2 * ‖z₁ - z₂‖) :=
        mul_le_mul_of_nonneg_left
          ((combCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_right norm_combCLM_le (norm_nonneg _))) hCR
    _ = (2 * gp.C₁ * gp.R_g) * ‖z₁ - z₂‖ := by ring

lemma histNonlin_fderiv_z_le {p : Model} (gp : GraphParams p) (n : ℕ)
    (z : ℝ × X) {q : ℝ × X} (hq : ‖q.2‖ < gp.R_g) :
    ‖fderiv ℝ (fun z' => histNonlin p gp n (z', q)) z‖ ≤ 2 * gp.C₁ * gp.R_g := by
  have hd : DifferentiableAt ℝ (fun u' => cutoffNonlin p gp.R_g n (u', q.2)) (combCLM z) :=
    DifferentiableAt.comp (g := cutoffNonlin p gp.R_g n) (f := fun u' => (u', q.2)) (combCLM z)
      (((gp.hcut_smooth n).contDiffOn_one.differentiableOn one_ne_zero (combCLM z, q.2)
        ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hq⟩).differentiableAt
        ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
          ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hq⟩))
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const q.2 _)).differentiableAt
  rw [show fderiv ℝ (fun z' => histNonlin p gp n (z', q)) z =
    (fderiv ℝ (fun u' => cutoffNonlin p gp.R_g n (u', q.2)) (combCLM z)).comp combCLM from
    (hd.hasFDerivAt.comp z combCLM.hasFDerivAt).fderiv]
  calc _ ≤ ‖fderiv ℝ (fun u' => cutoffNonlin p gp.R_g n (u', q.2)) (combCLM z)‖ * ‖combCLM‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (gp.C₁ * gp.R_g) * 2 := mul_le_mul (gp.hcut_Du n _ _ hq) norm_combCLM_le (norm_nonneg _)
        (mul_nonneg gp.hC₁_pos.le gp.hR_pos.le)
    _ = 2 * gp.C₁ * gp.R_g := by ring

lemma histNonlin_lip_q {p : Model} (gp : GraphParams p) (n : ℕ)
    (z : ℝ × X) {q₁ q₂ : ℝ × X} (hq₁ : ‖q₁.2‖ < gp.R_g) (hq₂ : ‖q₂.2‖ < gp.R_g) :
    ‖histNonlin p gp n (z, q₁) - histNonlin p gp n (z, q₂)‖ ≤ (gp.C₁ * gp.R_g) * ‖q₁.2 - q₂.2‖ := by
  have hdiff : ∀ v ∈ Metric.ball (0 : X) gp.R_g,
      DifferentiableAt ℝ (fun v' => cutoffNonlin p gp.R_g n (combCLM z, v')) v := fun v hv =>
    DifferentiableAt.comp (g := cutoffNonlin p gp.R_g n) (f := fun v' => (combCLM z, v')) v
      (((gp.hcut_smooth n).contDiffOn_one.differentiableOn one_ne_zero (combCLM z, v) ⟨trivial, hv⟩).differentiableAt
        ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, hv⟩))
      ((hasFDerivAt_const (combCLM z) v).prodMk (hasFDerivAt_id v)).differentiableAt
  exact (convex_ball (0 : X) gp.R_g).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun v hv => gp.hcut_Dv n _ v (by simpa [Metric.mem_ball, dist_zero_right] using hv))
    (by simpa [Metric.mem_ball, dist_zero_right] using hq₂)
    (by simpa [Metric.mem_ball, dist_zero_right] using hq₁)

/-! ### 3. Weighted-history contraction fixed point `histFix` -/

lemma hηmax_mem {p : Model} (gp : GraphParams p) : gp.ηmax ∈ Icc gp.η₀ gp.ηmax :=
  ⟨by
    have h1 : (1 : ℝ) ≤ (nlWeight 5 : ℝ) := by exact_mod_cast nlWeight_pos 5
    nlinarith [gp.hη_range, gp.hη₀_pos], le_rfl⟩

lemma lp_norm_K_le {p : Model} (hL : 0 < p.L) (gp : GraphParams p)
    {η : ℝ} (hη : η ∈ Icc gp.η₀ gp.ηmax) :
    ‖lpOp p hL η (lt_of_lt_of_le gp.hη₀_pos hη.1)
      (by linarith [hη.2, gp.hηmax_eq, mu_pos hL one_pos])‖ ≤
      max gp.η₀⁻¹ (μ p 1 - gp.ηmax)⁻¹ :=
  (norm_lpOp_le hL _ _).trans (max_le_max (inv_anti₀ gp.hη₀_pos hη.1)
    (inv_anti₀ (by linarith [gp.hηmax_eq, mu_pos hL one_pos]) (by linarith [hη.2])))

private lemma compHistP_lip_w {p : Model} (gp : GraphParams p) (n : ℕ)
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

lemma lpOp_contract {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {η : ℝ} (hη : η ∈ Icc gp.η₀ gp.ηmax) {q : ℝ × X} (hq : ‖q.2‖ < gp.R_g) :
    ContractingWith (1 / 2 : NNReal)
      (fun w : Hist (ℝ × X) =>
        lpInit p hL η (lt_of_lt_of_le gp.hη₀_pos hη.1) n q +
        lpOp p hL η (lt_of_lt_of_le gp.hη₀_pos hη.1)
          (by linarith [hη.2, gp.hηmax_eq, mu_pos hL one_pos])
          (compHistP η η (histNonlin p gp n) (w, q))) := by
  have hη0 : 0 < η := lt_of_lt_of_le gp.hη₀_pos hη.1
  have hη1 : η < μ p 1 := by linarith [hη.2, gp.hηmax_eq, mu_pos hL one_pos]
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ => ?_⟩
  simp only [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
  calc _ ≤ ‖lpOp p hL η hη0 hη1‖ * ((2 * gp.C₁ * gp.R_g) * ‖w₁ - w₂‖) :=
        ((lpOp p hL η hη0 hη1).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (compHistP_lip_w gp n hη0.le w₁ w₂ hq) (norm_nonneg _))
    _ = (‖lpOp p hL η hη0 hη1‖ * (2 * gp.C₁ * gp.R_g)) * ‖w₁ - w₂‖ := by ring
    _ ≤ (max gp.η₀⁻¹ (μ p 1 - gp.ηmax)⁻¹ * (2 * gp.C₁ * gp.R_g)) * ‖w₁ - w₂‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (lp_norm_K_le hL gp hη)
            (by have := gp.hC₁_pos; have := gp.hR_pos; positivity)) (norm_nonneg _)
    _ ≤ ((1 / 2 : NNReal) : ℝ) * ‖w₁ - w₂‖ :=
        mul_le_mul_of_nonneg_right (by simpa using gp.hK_small) (norm_nonneg _)

def histFix (p : Model) (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (q : ℝ × X) (η : ℝ) : Hist (ℝ × X) :=
  if h : η ∈ Icc gp.η₀ gp.ηmax ∧ ‖q.2‖ < gp.R_g then
    (lpOp_contract hL gp n h.1 h.2).fixedPoint _
  else 0

theorem histFix_eq {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {q : ℝ × X} (hq : ‖q.2‖ < gp.R_g) {η : ℝ} (hη : η ∈ Icc gp.η₀ gp.ηmax) :
    histFix p hL gp n q η =
      lpInit p hL η (lt_of_lt_of_le gp.hη₀_pos hη.1) n q +
      lpOp p hL η (lt_of_lt_of_le gp.hη₀_pos hη.1)
        (by linarith [hη.2, gp.hηmax_eq, mu_pos hL one_pos])
        (compHistP η η (histNonlin p gp n) (histFix p hL gp n q η, q)) := by
  simp only [histFix, hη, hq, and_self, ↓reduceDIte]
  exact ((lpOp_contract hL gp n hη hq).fixedPoint_isFixedPt).symm

theorem histFix_unique {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {q : ℝ × X} (hq : ‖q.2‖ < gp.R_g) {η : ℝ} (hη : η ∈ Icc gp.η₀ gp.ηmax)
    {w : Hist (ℝ × X)}
    (hw : w = lpInit p hL η (lt_of_lt_of_le gp.hη₀_pos hη.1) n q +
      lpOp p hL η (lt_of_lt_of_le gp.hη₀_pos hη.1)
        (by linarith [hη.2, gp.hηmax_eq, mu_pos hL one_pos])
        (compHistP η η (histNonlin p gp n) (w, q))) :
    w = histFix p hL gp n q η := by
  simp only [histFix, hη, hq, and_self, ↓reduceDIte]
  exact (lpOp_contract hL gp n hη hq).fixedPoint_unique hw.symm

attribute [irreducible] histFix

theorem histFix_compat {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {q : ℝ × X} (hq : ‖q.2‖ < gp.R_g) {α β : ℝ} (h : α ≤ β)
    (hα : α ∈ Icc gp.η₀ gp.ηmax) (hβ : β ∈ Icc gp.η₀ gp.ηmax) :
    histEmbed (ℝ × X) h (histFix p hL gp n q α) = histFix p hL gp n q β := by
  refine histFix_unique hL gp n hq hβ ?_
  have hα0 : 0 < α := lt_of_lt_of_le gp.hη₀_pos hα.1
  have hα1 : α < μ p 1 := by linarith [hα.2, gp.hηmax_eq, mu_pos hL one_pos]
  have hβ0 : 0 < β := lt_of_lt_of_le gp.hη₀_pos hβ.1
  have hβ1 : β < μ p 1 := by linarith [hβ.2, gp.hηmax_eq, mu_pos hL one_pos]
  conv_lhs => rw [histFix_eq hL gp n hq hα, map_add]
  rw [lpInit_compat hL h hα0 hβ0 n q]
  congr 1
  have hkc := congrArg (fun T => T (compHistP α α (histNonlin p gp n) (histFix p hL gp n q α, q)))
    (lpOp_compat hL h hα0 hα1 hβ0 hβ1)
  simp only [ContinuousLinearMap.comp_apply] at hkc
  rw [hkc]; congr 1
  refine BoundedContinuousFunction.ext fun t => ?_
  rw [histEmbed_apply, compHistP_histNonlin_eval gp n hα0.le _ hq t,
    compHistP_histNonlin_eval gp n hβ0.le _ hq t, histEmbed_apply,
    smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add,
    show (β - α) * t.val + α * t.val = β * t.val by ring,
    show -β * t.val + (β - α) * t.val = -α * t.val by ring]

/-! ### 4. `graphFluct`, `graphU`, and basic algebraic properties -/

def zeroIic : Iic (0 : ℝ) := ⟨0, mem_Iic.mpr le_rfl⟩

def graphFluct (p : Model) (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (a : ℝ) (v : X) : X :=
  (histEval0 (ℝ × X) (histFix p hL gp n (a, v) gp.ηmax)).2

def graphU (p : Model) (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (a : ℝ) (v : X) : X :=
  flat a + graphFluct p hL gp n a v

private lemma avg_add (u v : X) : avg (u + v) = avg u + avg v := map_add avgCLM u v
private lemma avg_smul (c : ℝ) (u : X) : avg (c • u) = c * avg u := map_smul avgCLM c u
private lemma proj_add (n : ℕ) (u v : X) : proj n (u + v) = proj n u + proj n v := by
  rw [← projCLM_eq_proj n, map_add, projCLM_eq_proj, projCLM_eq_proj]
private lemma proj_smul (n : ℕ) (c : ℝ) (u : X) : proj n (c • u) = c • proj n u := by
  rw [← projCLM_eq_proj n, map_smul, projCLM_eq_proj]

private lemma compHistP_indep_a {p : Model} (gp : GraphParams p) (n : ℕ)
    {η : ℝ} (hη0 : 0 ≤ η) (w : Hist (ℝ × X)) (a₁ a₂ : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    compHistP η η (histNonlin p gp n) (w, (a₂, v)) =
      compHistP η η (histNonlin p gp n) (w, (a₁, v)) :=
  BoundedContinuousFunction.ext fun t => by
    have h1 := compHistP_histNonlin_eval gp n (α := η) (β := η) hη0 w (q := (a₂, v)) hv t
    have h2 := compHistP_histNonlin_eval gp n (α := η) (β := η) hη0 w (q := (a₁, v)) hv t
    rw [h1, h2]
    rfl

theorem avg_graphFluct {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    avg (graphFluct p hL gp n a v) = 0 := by
  have hη := hηmax_mem gp
  have hfx := congrArg (fun w : Hist (ℝ × X) => (w zeroIic).2)
    (histFix_eq hL gp n (q := (a, v)) hv hη)
  change avg (histFix p hL gp n (a, v) gp.ηmax zeroIic).2 = 0
  rw [hfx, FunLike.coe_add, Pi.add_apply, Prod.snd_add, avg_add,
    avg_lpInit_snd, avg_lpOp_snd, add_zero]

theorem avg_graphU {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    avg (graphU p hL gp n a v) = a := by
  rw [graphU, avg_add, avg_graphFluct hL gp n a hv, add_zero]
  simp [avg, flat_apply]

theorem proj_graphFluct {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    proj n (graphFluct p hL gp n a v) = graphFluct p hL gp n a v := by
  have hη := hηmax_mem gp
  have hη0 : 0 ≤ gp.ηmax := (lt_of_lt_of_le gp.hη₀_pos hη.1).le
  let f : Hist X := compHistP gp.ηmax gp.ηmax (histNonlin p gp n)
    (histFix p hL gp n (a, v) gp.ηmax, (a, v))
  have hf_proj : ∀ t, proj n (f t) = f t := fun t => by
    have h1 := compHistP_histNonlin_eval gp n (α := gp.ηmax) (β := gp.ηmax) hη0
      (histFix p hL gp n (a, v) gp.ηmax) (q := (a, v)) hv t
    change proj n (compHistP gp.ηmax gp.ηmax (histNonlin p gp n)
      (histFix p hL gp n (a, v) gp.ηmax, (a, v)) t) = _
    rw [h1]
    simp only [histNonlin, cutoffNonlin, proj_smul, proj_idem]
  have hfx := congrArg (fun w : Hist (ℝ × X) => (w zeroIic).2)
    (histFix_eq hL gp n (q := (a, v)) hv hη)
  change proj n (histFix p hL gp n (a, v) gp.ηmax zeroIic).2 =
    (histFix p hL gp n (a, v) gp.ηmax zeroIic).2
  rw [hfx, FunLike.coe_add, Pi.add_apply, Prod.snd_add, proj_add,
    proj_lpInit_snd, proj_lpOp_snd hL _ _ n hf_proj zeroIic]

theorem proj_graphU {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    proj n (graphU p hL gp n a v) = graphU p hL gp n a v := by
  rw [graphU, ← projCLM_eq_proj n, map_add, projCLM_eq_proj, projCLM_eq_proj,
    proj_graphFluct hL gp n a hv]
  congr 1; ext j; simp only [proj_apply, flat_apply]
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj]

lemma value_flat {p : Model} (c x : ℝ) : value p (flat c) x = c := by
  unfold value
  rw [tsum_eq_single 0]
  · simp [coef, q_zero, mode, flat_apply]
  · intro j hj; simp [coef, flat_apply, hj]

theorem Q_cutoffNonlin_flat {p : Model} (hL : 0 < p.L) (R : ℝ) (n : ℕ) (α b : ℝ) :
    Q (cutoffNonlin p R n (flat α, flat b)) = 0 := by
  ext j
  by_cases hj : j = 0
  · simp [Q_apply, hj]
  · simp only [Q_apply, hj, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply, cutoffNonlin,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, proj_apply]
    have h0 : pointwise p (r0React p) 0 (flat α) (flat b) j = 0 := by
      unfold pointwise analysis
      simp_rw [value_flat]
      rw [intervalIntegral.integral_const_mul]
      have hint : ∫ x in -(p.L / 2)..(p.L / 2), mode p j x = 0 := by
        have h1 := integral_mode_mul_mode hL j 0
        have hm0 : ∀ x, mode p j x * mode p 0 x = mode p j x := fun x => by simp [mode]
        simp_rw [hm0] at h1
        rw [ite_eq_right hj] at h1
        exact (div_eq_zero_iff.mp h1).resolve_right hL.ne'
      rw [hint, mul_zero, mul_zero, zero_div]
    have hbun : rawNonlin p (flat α) (flat b) j = 0 := by
      unfold rawNonlin bundle
      by_cases hm : Memℓp (pointwise p (r0React p) 0 (flat α) (flat b)) 2
      · simp [hm, h0]
      · simp [hm]
    split_ifs <;> simp [hbun]

theorem graphFluct_flat {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a b : ℝ) (hb : |b| < gp.R_g) :
    graphFluct p hL gp n a (flat b) = 0 := by
  have hq : ‖(a, flat b).2‖ < gp.R_g := by simpa [norm_flat] using hb
  have hη := hηmax_mem gp
  have hη0 : 0 < gp.ηmax := lt_of_lt_of_le gp.hη₀_pos hη.1
  have hη1 : gp.ηmax < μ p 1 := by linarith [gp.hηmax_eq, mu_pos hL one_pos]
  let Φ : Hist (ℝ × X) → Hist (ℝ × X) := fun w =>
    lpInit p hL gp.ηmax hη0 n (a, flat b) +
    lpOp p hL gp.ηmax hη0 hη1 (compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (w, (a, flat b)))
  have hhc := lpOp_contract hL gp n hη hq
  have hinv : ∀ k : ℕ, ∀ t : Iic (0 : ℝ), (Φ^[k] 0 t).2 = 0 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro t
      rw [Function.iterate_succ_apply']
      change (lpInit p hL gp.ηmax hη0 n (a, flat b) t).2 +
        lpOpFun2 p gp.ηmax (compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (Φ^[k] 0, (a, flat b))) t = 0
      have h1 : (lpInit p hL gp.ηmax hη0 n (a, flat b) t).2 = 0 := by
        rw [lpInit_apply]; dsimp only
        have hpf : invLapQ p hL (proj n (flat b)) = 0 := by
          ext j; simp only [invLapQ_apply, proj_apply, flat_apply, lp.coeFn_zero, Pi.zero_apply]
          by_cases hj : j = 0
          · simp [hj]
          · simp [hj]
        simp [hpf]
      have h2 : lpOpFun2 p gp.ηmax (compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (Φ^[k] 0, (a, flat b))) t = 0 := by
        unfold lpOpFun2
        refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun τ hτ => ?_).trans
          (MeasureTheory.integral_zero ℝ X)
        set s := clampNeg (t.val - τ)
        have hcomb : combCLM (Real.exp (-gp.ηmax * s.val) • Φ^[k] 0 s) =
            flat (Real.exp (-gp.ηmax * s.val) * (Φ^[k] 0 s).1) := by
          rw [combCLM_apply, Prod.smul_fst, Prod.smul_snd, ih s, smul_zero, add_zero, smul_eq_mul]
        have hQ0 : Q (compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (Φ^[k] 0, (a, flat b)) s) = 0 := by
          rw [compHistP_histNonlin_eval gp n hη0.le _ hq s, ← QCLM_eq_Q, map_smul, QCLM_eq_Q,
            histNonlin, hcomb, Q_cutoffNonlin_flat hL, smul_zero]
        rw [hQ0, ← heatCLM_eq_heat p τ hτ, map_zero, smul_zero]
      rw [h1, h2, add_zero]
  have htend : Tendsto (fun k => ((Φ^[k] 0) zeroIic).2) atTop (𝓝 (graphFluct p hL gp n a (flat b))) := by
    have h2 : Tendsto (fun k => ((Φ^[k] 0) zeroIic).2) atTop (𝓝 (((hhc.fixedPoint Φ) zeroIic).2)) :=
      (continuous_snd.comp (histEval0 (ℝ × X)).continuous).continuousAt.tendsto.comp
        (hhc.tendsto_iterate_fixedPoint (0 : Hist (ℝ × X)))
    have hfp : ((hhc.fixedPoint Φ) zeroIic).2 = graphFluct p hL gp n a (flat b) := by
      change ((hhc.fixedPoint Φ) zeroIic).2 = (histFix p hL gp n (a, flat b) gp.ηmax zeroIic).2
      have hfix_Φ : hhc.fixedPoint Φ = Φ (hhc.fixedPoint Φ) := hhc.fixedPoint_isFixedPt.symm
      rw [histFix_unique hL gp n (q := (a, flat b)) hq hη hfix_Φ]
    rwa [hfp] at h2
  have hconst : (fun k => ((Φ^[k] 0) zeroIic).2) = fun _ => (0 : X) := funext fun k => hinv k zeroIic
  rw [hconst] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-! ### 5. `C⁵` regularity and uniform Lipschitz estimates -/

theorem contDiffOn_histFix_five {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) :
    ContDiffOn ℝ 5 (fun q : ℝ × X => histFix p hL gp n q gp.ηmax)
      (univ ×ˢ Metric.ball (0 : X) gp.R_g) := by
  let K : ∀ η, Hist X →L[ℝ] Hist (ℝ × X) := fun η =>
    if h : η ∈ Icc gp.η₀ gp.ηmax then
      lpOp p hL η (lt_of_lt_of_le gp.hη₀_pos h.1)
        (by linarith [h.2, gp.hηmax_eq, mu_pos hL one_pos])
    else 0
  let L₀ : (ℝ × X) → ∀ η, Hist (ℝ × X) := fun q η =>
    if h : η ∈ Icc gp.η₀ gp.ηmax then
      lpInit p hL η (lt_of_lt_of_le gp.hη₀_pos h.1) n q
    else 0
  exact contDiffOn_nonlinear_scale_fix 5 (isOpen_univ.prod Metric.isOpen_ball)
    (convex_univ.prod (convex_ball 0 gp.R_g)) (histNonlin_smooth gp n)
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
    gp.ηmax ⟨gp.hη_range, le_rfl⟩

theorem contDiffAt_graphFluct_five {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    ContDiffAt ℝ 5 (fun y : ℝ × X => graphFluct p hL gp n y.1 y.2) (a, v) :=
  (((ContinuousLinearMap.snd ℝ ℝ X).comp (histEval0 (ℝ × X))).contDiff.contDiffAt.of_le le_top).comp
    (a, v) ((contDiffOn_histFix_five hL gp n).contDiffAt
      ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
        ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩))

theorem contDiffAt_graphU_five {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    ContDiffAt ℝ 5 (fun y : ℝ × X => graphU p hL gp n y.1 y.2) (a, v) :=
  ((flatCLM.contDiff.contDiffAt.of_le le_top).comp (a, v) (contDiffAt_fst (n := 5))).add
    (contDiffAt_graphFluct_five hL gp n a hv)

private lemma norm_lpInit_a_le {p : Model} (hL : 0 < p.L) {η : ℝ} (hη0 : 0 < η) (n : ℕ) (da : ℝ) :
    ‖lpInit p hL η hη0 n (da, 0)‖ ≤ |da| := by
  refine (BoundedContinuousFunction.norm_le (abs_nonneg _)).mpr fun t => ?_
  have ht_le : t.val ≤ 0 := t.property
  rw [lpInit_apply, Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs, show avg (0 : X) = 0 by simp [avg], mul_zero, sub_zero, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hη0.le ht_le)) (abs_nonneg _)).trans_eq (one_mul _)
  · rw [show proj n (0 : X) = 0 by ext j; simp [proj_apply], map_zero, neg_zero, smul_zero, norm_zero]
    exact abs_nonneg _

private lemma norm_lpOp_snd_zero_le {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (f : Hist X) :
    let hη := hηmax_mem gp
    ‖(lpOp p hL gp.ηmax (lt_of_lt_of_le gp.hη₀_pos hη.1)
      (by linarith [hη.2, gp.hηmax_eq, mu_pos hL one_pos]) f zeroIic).2‖ ≤ (2 / μ p 1) * ‖f‖ := by
  intro hη
  have hμ : μ p 1 - gp.ηmax = μ p 1 / 2 := by rw [gp.hηmax_eq]; ring
  have hc : 0 < μ p 1 - gp.ηmax := by rw [hμ]; exact half_pos (mu_pos hL one_pos)
  change ‖lpOpFun2 p gp.ηmax f zeroIic‖ ≤ _; unfold lpOpFun2
  calc ‖∫ τ in Ici (0 : ℝ), Real.exp (gp.ηmax * τ) • heat p τ (Q (f (clampNeg (0 - τ))))‖
      ≤ ∫ τ in Ici (0 : ℝ), Real.exp (-(μ p 1 - gp.ηmax) * τ) * ‖f‖ :=
        norm_integral_le_of_norm_le
          (((integrableOn_exp_mul_Ioi (a := -(μ p 1 - gp.ηmax)) (by linarith) 0).congr_set_ae
            Ioi_ae_eq_Ici.symm).mul_const ‖f‖)
          ((ae_restrict_mem measurableSet_Ici).mono fun τ hτ => by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            calc _ ≤ Real.exp (gp.ηmax * τ) * (Real.exp (-μ p 1 * τ) * ‖f‖) :=
                  mul_le_mul_of_nonneg_left ((norm_heat_Q_le p hτ _).trans
                    (mul_le_mul_of_nonneg_left ((norm_Q_le _).trans
                      (BoundedContinuousFunction.norm_coe_le_norm f _)) (Real.exp_pos _).le))
                    (Real.exp_pos _).le
              _ = Real.exp (-(μ p 1 - gp.ηmax) * τ) * ‖f‖ := by
                  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring)
    _ = (μ p 1 - gp.ηmax)⁻¹ * ‖f‖ := by
        rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_Ici_eq_integral_Ioi,
          integral_exp_mul_Ioi (a := -(μ p 1 - gp.ηmax)) (by linarith) 0]
        congr 1; simp only [mul_zero, Real.exp_zero]
        have hne : gp.ηmax - μ p 1 ≠ 0 := by linarith
        field_simp [hc.ne', hne]
    _ = (2 / μ p 1) * ‖f‖ := by rw [hμ]; field_simp [(mu_pos hL one_pos).ne']

private lemma norm_histFix_sub_a {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a₁ a₂ : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    ‖histFix p hL gp n (a₁, v) gp.ηmax - histFix p hL gp n (a₂, v) gp.ηmax‖ ≤ 2 * |a₁ - a₂| := by
  have hη := hηmax_mem gp
  have hη0 : 0 < gp.ηmax := lt_of_lt_of_le gp.hη₀_pos hη.1
  have hη1 : gp.ηmax < μ p 1 := by linarith [gp.hηmax_eq, mu_pos hL one_pos]
  have h1 := histFix_eq hL gp n (q := (a₁, v)) hv hη
  have h2 := histFix_eq hL gp n (q := (a₂, v)) hv hη
  have hN := compHistP_indep_a gp n hη0.le (histFix p hL gp n (a₂, v) gp.ηmax) a₁ a₂ hv
  rw [hN] at h2
  have hdiff_eq : histFix p hL gp n (a₁, v) gp.ηmax - histFix p hL gp n (a₂, v) gp.ηmax =
      lpInit p hL gp.ηmax hη0 n (a₁ - a₂, 0) +
      lpOp p hL gp.ηmax hη0 hη1
        (compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (histFix p hL gp n (a₁, v) gp.ηmax, (a₁, v)) -
         compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (histFix p hL gp n (a₂, v) gp.ηmax, (a₁, v))) := by
    have hsub : ((a₁ - a₂, (0 : X)) : ℝ × X) = (a₁, v) - (a₂, v) := Prod.ext rfl (sub_self v).symm
    rw [hsub, map_sub, map_sub]
    calc histFix p hL gp n (a₁, v) gp.ηmax - histFix p hL gp n (a₂, v) gp.ηmax
        = (lpInit p hL gp.ηmax hη0 n (a₁, v) +
            lpOp p hL gp.ηmax hη0 hη1
              (compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (histFix p hL gp n (a₁, v) gp.ηmax, (a₁, v)))) -
          (lpInit p hL gp.ηmax hη0 n (a₂, v) +
            lpOp p hL gp.ηmax hη0 hη1
              (compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (histFix p hL gp n (a₂, v) gp.ηmax, (a₁, v)))) := by
          exact congrArg₂ (· - ·) h1 h2
      _ = _ := by abel
  have hinit_bd := norm_lpInit_a_le hL hη0 n (a₁ - a₂)
  have hlip_bd := compHistP_lip_w gp n hη0.le
    (histFix p hL gp n (a₁, v) gp.ηmax) (histFix p hL gp n (a₂, v) gp.ηmax) (q := (a₁, v)) hv
  have hK_bd := ((lpOp p hL gp.ηmax hη0 hη1).le_opNorm _).trans
    (mul_le_mul (lp_norm_K_le hL gp hη) hlip_bd (norm_nonneg _) (by positivity))
  have hK_half := mul_le_mul_of_nonneg_right gp.hK_small
    (norm_nonneg (histFix p hL gp n (a₁, v) gp.ηmax - histFix p hL gp n (a₂, v) gp.ηmax))
  have htri : ‖histFix p hL gp n (a₁, v) gp.ηmax - histFix p hL gp n (a₂, v) gp.ηmax‖ ≤ _ :=
    hdiff_eq ▸ norm_add_le _ _
  linarith

theorem graphFluct_lipschitz_a {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a₁ a₂ : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    ‖graphFluct p hL gp n a₁ v - graphFluct p hL gp n a₂ v‖ ≤ (1 / 4) * |a₁ - a₂| := by
  have hη := hηmax_mem gp
  have hη0 : 0 < gp.ηmax := lt_of_lt_of_le gp.hη₀_pos hη.1
  have hη1 : gp.ηmax < μ p 1 := by linarith [gp.hηmax_eq, mu_pos hL one_pos]
  have h1 := congrArg (fun w : Hist (ℝ × X) => (w zeroIic).2) (histFix_eq hL gp n (q := (a₁, v)) hv hη)
  have h2_raw := histFix_eq hL gp n (q := (a₂, v)) hv hη
  rw [compHistP_indep_a gp n hη0.le (histFix p hL gp n (a₂, v) gp.ηmax) a₁ a₂ hv] at h2_raw
  have h2 := congrArg (fun w : Hist (ℝ × X) => (w zeroIic).2) h2_raw
  have hi : (lpInit p hL gp.ηmax hη0 n (a₁, v) zeroIic).2 =
      (lpInit p hL gp.ηmax hη0 n (a₂, v) zeroIic).2 := by simp [lpInit_apply]
  have heq_sub : graphFluct p hL gp n a₁ v - graphFluct p hL gp n a₂ v =
      (lpOp p hL gp.ηmax hη0 hη1
        (compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (histFix p hL gp n (a₁, v) gp.ηmax, (a₁, v)) -
         compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (histFix p hL gp n (a₂, v) gp.ηmax, (a₁, v))) zeroIic).2 := by
    change (histFix p hL gp n (a₁, v) gp.ηmax zeroIic).2 -
      (histFix p hL gp n (a₂, v) gp.ηmax zeroIic).2 = _
    rw [h1, h2, FunLike.coe_add, Pi.add_apply, Prod.snd_add,
      FunLike.coe_add, Pi.add_apply, Prod.snd_add, hi, add_sub_add_left_eq_sub,
      map_sub, FunLike.coe_sub, Pi.sub_apply, Prod.snd_sub]
  rw [heq_sub]
  have hlip_bd := compHistP_lip_w gp n hη0.le
    (histFix p hL gp n (a₁, v) gp.ηmax) (histFix p hL gp n (a₂, v) gp.ηmax) (q := (a₁, v)) hv
  calc _ ≤ (2 / μ p 1) * _ := norm_lpOp_snd_zero_le hL gp _
    _ ≤ (2 / μ p 1) * ((2 * gp.C₁ * gp.R_g) * (2 * |a₁ - a₂|)) :=
        mul_le_mul_of_nonneg_left
          (hlip_bd.trans
            (mul_le_mul_of_nonneg_left (norm_histFix_sub_a hL gp n a₁ a₂ hv)
              (by have := gp.hC₁_pos; have := gp.hR_pos; positivity)))
          (by have := mu_pos hL one_pos; positivity)
    _ = ((8 * gp.C₁ / μ p 1) * gp.R_g) * |a₁ - a₂| := by ring
    _ ≤ (1 / 4) * |a₁ - a₂| := mul_le_mul_of_nonneg_right gp.hLip_a_small (abs_nonneg _)

theorem norm_deriv_graphFluct_a_le {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    ‖deriv (fun b => graphFluct p hL gp n b v) a‖ ≤ 1 / 4 := by
  have hlip : LipschitzWith (1 / 4 : NNReal) (fun b => graphFluct p hL gp n b v) :=
    lipschitzWith_iff_dist_le_mul.mpr fun b₁ b₂ => by
      simpa [dist_eq_norm, Real.dist_eq] using graphFluct_lipschitz_a hL gp n b₁ b₂ hv
  exact (norm_deriv_le_of_lipschitz (f := fun b => graphFluct p hL gp n b v) hlip).trans_eq (by norm_num)

theorem graphFluct_lipschitz_v {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v₁ v₂ : X} (hv₁ : ‖v₁‖ < gp.R_g) (hv₂ : ‖v₂‖ < gp.R_g) :
    ‖graphFluct p hL gp n a v₁ - graphFluct p hL gp n a v₂‖ ≤ gp.C_v * ‖v₁ - v₂‖ := by
  have hη := hηmax_mem gp
  have hη0 : 0 < gp.ηmax := lt_of_lt_of_le gp.hη₀_pos hη.1
  have hη1 : gp.ηmax < μ p 1 := by linarith [gp.hηmax_eq, mu_pos hL one_pos]
  let L := lpInit p hL gp.ηmax hη0 n
  let K := lpOp p hL gp.ηmax hη0 hη1
  let w₁ := histFix p hL gp n (a, v₁) gp.ηmax
  let w₂ := histFix p hL gp n (a, v₂) gp.ηmax
  let f₁ := compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (w₁, (a, v₁))
  let f₂ := compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (w₂, (a, v₂))
  have h1 : w₁ = L (a, v₁) + K f₁ := histFix_eq hL gp n (q := (a, v₁)) hv₁ hη
  have h2 : w₂ = L (a, v₂) + K f₂ := histFix_eq hL gp n (q := (a, v₂)) hv₂ hη
  have hdiff_eq : w₁ - w₂ = L (0, v₁ - v₂) + K (f₁ - f₂) := by
    rw [show ((0 : ℝ), v₁ - v₂) = (a, v₁) - (a, v₂) from Prod.ext (sub_self a).symm rfl,
      map_sub L, map_sub K, h1, h2]; abel
  have hinit_bd : ‖L (0, v₁ - v₂)‖ ≤ max (1 + gp.ηmax⁻¹) (μ p 1)⁻¹ * ‖v₁ - v₂‖ := by
    have := L.le_opNorm (0, v₁ - v₂)
    rw [show ‖((0 : ℝ), v₁ - v₂)‖ = ‖v₁ - v₂‖ by simp [Prod.norm_def]] at this
    exact this.trans (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (by have := mu_pos hL one_pos; positivity) _) (norm_nonneg _))
  have hcomp_bd : ‖f₁ - f₂‖ ≤ (2 * gp.C₁ * gp.R_g) * ‖w₁ - w₂‖ + (gp.C₁ * gp.R_g) * ‖v₁ - v₂‖ := by
    refine (BoundedContinuousFunction.norm_le (by have := gp.hC₁_pos; have := gp.hR_pos; positivity)).mpr fun t => ?_
    have ht_le : t.val ≤ 0 := t.property
    rw [FunLike.coe_sub, Pi.sub_apply,
      compHistP_histNonlin_eval gp n (α := gp.ηmax) (β := gp.ηmax) hη0.le w₁ (q := (a, v₁)) hv₁ t,
      compHistP_histNonlin_eval gp n (α := gp.ηmax) (β := gp.ηmax) hη0.le w₂ (q := (a, v₂)) hv₂ t,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsplit := norm_add_le
      (histNonlin p gp n (Real.exp (-gp.ηmax * t.val) • w₁ t, (a, v₁)) -
       histNonlin p gp n (Real.exp (-gp.ηmax * t.val) • w₂ t, (a, v₁)))
      (histNonlin p gp n (Real.exp (-gp.ηmax * t.val) • w₂ t, (a, v₁)) -
       histNonlin p gp n (Real.exp (-gp.ηmax * t.val) • w₂ t, (a, v₂)))
    rw [sub_add_sub_cancel] at hsplit
    have hlip1 := histNonlin_lip_z gp n (z₁ := Real.exp (-gp.ηmax * t.val) • w₁ t)
      (z₂ := Real.exp (-gp.ηmax * t.val) • w₂ t) (q := (a, v₁)) hv₁
    have hlip2 := histNonlin_lip_q gp n (Real.exp (-gp.ηmax * t.val) • w₂ t)
      (q₁ := (a, v₁)) (q₂ := (a, v₂)) hv₁ hv₂
    have he1 : Real.exp (gp.ηmax * t.val) * Real.exp (-gp.ηmax * t.val) = 1 := by rw [← Real.exp_add]; simp
    have he_le : Real.exp (gp.ηmax * t.val) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hη0.le ht_le)
    calc Real.exp (gp.ηmax * t.val) * _
        ≤ Real.exp (gp.ηmax * t.val) *
            ((2 * gp.C₁ * gp.R_g) * ‖Real.exp (-gp.ηmax * t.val) • (w₁ t - w₂ t)‖ +
             (gp.C₁ * gp.R_g) * ‖v₁ - v₂‖) :=
          mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add (by rwa [← smul_sub] at hlip1) hlip2))
            (Real.exp_pos _).le
      _ = (2 * gp.C₁ * gp.R_g) * ‖(w₁ - w₂) t‖ +
            Real.exp (gp.ηmax * t.val) * ((gp.C₁ * gp.R_g) * ‖v₁ - v₂‖) := by
          rw [mul_add, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; congr 1
          calc _ = (Real.exp (gp.ηmax * t.val) * Real.exp (-gp.ηmax * t.val)) *
                ((2 * gp.C₁ * gp.R_g) * ‖w₁ t - w₂ t‖) := by ring
            _ = _ := by rw [he1, one_mul, FunLike.coe_sub, Pi.sub_apply]
      _ ≤ (2 * gp.C₁ * gp.R_g) * ‖w₁ - w₂‖ + 1 * ((gp.C₁ * gp.R_g) * ‖v₁ - v₂‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm (w₁ - w₂) t)
              (by have := gp.hC₁_pos; have := gp.hR_pos; positivity))
            (mul_le_mul_of_nonneg_right he_le (by have := gp.hC₁_pos; have := gp.hR_pos; positivity))
      _ = _ := by ring
  have hK_bd : ‖K (f₁ - f₂)‖ ≤ max gp.η₀⁻¹ (μ p 1 - gp.ηmax)⁻¹ *
      ((2 * gp.C₁ * gp.R_g) * ‖w₁ - w₂‖ + (gp.C₁ * gp.R_g) * ‖v₁ - v₂‖) :=
    (K.le_opNorm _).trans (mul_le_mul (lp_norm_K_le hL gp hη) hcomp_bd (norm_nonneg _) (by positivity))
  have hK_half : max gp.η₀⁻¹ (μ p 1 - gp.ηmax)⁻¹ * (2 * gp.C₁ * gp.R_g) * ‖w₁ - w₂‖ ≤ (1 / 2) * ‖w₁ - w₂‖ :=
    mul_le_mul_of_nonneg_right gp.hK_small (norm_nonneg _)
  have htri : ‖w₁ - w₂‖ ≤ ‖L (0, v₁ - v₂)‖ + ‖K (f₁ - f₂)‖ := by rw [hdiff_eq]; exact norm_add_le _ _
  have hw_bd : ‖w₁ - w₂‖ ≤ gp.C_v * ‖v₁ - v₂‖ := by rw [gp.hC_v_eq]; linarith
  exact ((le_max_right _ _ : ‖((w₁ - w₂) zeroIic).2‖ ≤ ‖(w₁ - w₂) zeroIic‖).trans
    (BoundedContinuousFunction.norm_coe_le_norm (w₁ - w₂) zeroIic)).trans hw_bd

theorem norm_graphFluct_le_Q {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    ‖graphFluct p hL gp n a v‖ ≤ gp.C_v * ‖Q v‖ := by
  have hav_le : |avg v| ≤ ‖v‖ := lp.norm_apply_le_norm (by simp) v 0
  have hfb : ‖flat (avg v)‖ < gp.R_g := by rw [norm_flat]; exact lt_of_le_of_lt hav_le hv
  have hsub : v - flat (avg v) = Q v := by
    ext j; rw [lp.coeFn_sub, Pi.sub_apply, flat_apply, Q_apply]
    by_cases hj : j = 0 <;> simp [hj, avg]
  have h := graphFluct_lipschitz_v hL gp n a hv hfb
  rw [graphFluct_flat hL gp n a (avg v) (lt_of_le_of_lt hav_le hv), sub_zero, hsub] at h
  exact h

theorem norm_graphU_lt {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a : ℝ} (ha : |a| < gp.A_g) {v : X} (hv : ‖v‖ < gp.V_g) :
    ‖graphU p hL gp n a v‖ < gp.R_g / 2 := by
  have hvR : ‖v‖ < gp.R_g := lt_of_lt_of_le hv gp.hV_le_R
  have hf := (norm_graphFluct_le_Q hL gp n a hvR).trans
    (mul_le_mul_of_nonneg_left (norm_Q_le v) gp.hC_v_pos.le)
  have hfv : gp.C_v * ‖v‖ < gp.R_g / 4 := by
    have h1 : ‖v‖ < gp.R_g / (4 * (gp.C_v + 1)) := lt_of_lt_of_le hv gp.hV_le_ctrl
    have hpos : 0 < gp.C_v + 1 := by linarith [gp.hC_v_pos]
    calc gp.C_v * ‖v‖ ≤ (gp.C_v + 1) * ‖v‖ := by gcongr; linarith
      _ < (gp.C_v + 1) * (gp.R_g / (4 * (gp.C_v + 1))) := by gcongr
      _ = gp.R_g / 4 := by field_simp [hpos.ne']
  calc ‖graphU p hL gp n a v‖ ≤ ‖flat a‖ + ‖graphFluct p hL gp n a v‖ := norm_add_le _ _
    _ = |a| + ‖graphFluct p hL gp n a v‖ := by rw [norm_flat]
    _ < gp.R_g / 4 + gp.R_g / 4 := by linarith [gp.hA_eq]
    _ = gp.R_g / 2 := by ring

theorem safe_graphU {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a : ℝ} (ha : |a| < gp.A_g) {v : X} (hv : ‖v‖ < gp.V_g) :
    safe p 0 (graphU p hL gp n a v) v :=
  gp.hsafe _ _ (by linarith [norm_graphU_lt hL gp n ha hv, gp.hR_pos]) (lt_of_lt_of_le hv gp.hV_le_R)

/-! ### 6. Local equilibrium characterization -/

private lemma flat_add_Q_eq {u : X} {a : ℝ} (havg : avg u = a) : flat a + Q u = u := by
  ext j; rw [lp.coeFn_add, Pi.add_apply, flat_apply, Q_apply]
  by_cases hj : j = 0 <;> simp [hj, ← havg, avg]

theorem eq_graphU_of_equil {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a : ℝ} {u v : X} (hu : ‖u‖ ≤ gp.R_g) (hv : ‖v‖ < gp.R_g)
    (havg : avg u = a) (hproj : proj n u = u) (hlap : lap p u (-F p n 0 u v)) :
    u = graphU p hL gp n a v := by
  have hη := hηmax_mem gp
  have hη0 : 0 < gp.ηmax := lt_of_lt_of_le gp.hη₀_pos hη.1
  have hη1 : gp.ηmax < μ p 1 := by linarith [gp.hηmax_eq, mu_pos hL one_pos]
  set η := gp.ηmax
  let w_eq : Hist (ℝ × X) :=
    histMk (fun t => (Real.exp (η * t.val) * a, Real.exp (η * t.val) • Q u))
      (((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul continuous_const).prodMk
        ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul continuous_const))
      (max |a| ‖Q u‖) (by positivity)
      fun t => by
        have ht_le : t.val ≤ 0 := t.property
        have he : Real.exp (η * t.val) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hη0.le ht_le)
        rw [Prod.norm_def]
        exact max_le
          (by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans (by rw [one_mul]; exact le_max_left _ _))
          (by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
              exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans (by rw [one_mul]; exact le_max_right _ _))
  have hcomb_eq : ∀ s : Iic (0 : ℝ), combCLM (Real.exp (-η * s.val) • w_eq s) = u := fun s => by
    rw [combCLM_apply, Prod.smul_fst, Prod.smul_snd, histMk_apply,
      smul_eq_mul, ← mul_assoc, smul_smul, ← Real.exp_add,
      show -η * s.val + η * s.val = 0 by ring, Real.exp_zero, one_mul, one_smul]
    exact flat_add_Q_eq havg
  have hfix : w_eq = lpInit p hL η hη0 n (a, v) +
      lpOp p hL η hη0 hη1 (compHistP η η (histNonlin p gp n) (w_eq, (a, v))) := by
    refine BoundedContinuousFunction.ext fun t => Prod.ext ?_ ?_
    · change Real.exp (η * t.val) * a =
        Real.exp (η * t.val) * (a - t.val * avg v) -
        ∫ s in t.val..(0 : ℝ), Real.exp (η * (t.val - s)) *
          avg (compHistP η η (histNonlin p gp n) (w_eq, (a, v)) (clampNeg s))
      have havg_f : avg (F p n 0 u v) = 0 := by
        have h0 := hlap 0; simp only [mu_zero, lp.coeFn_neg, Pi.neg_apply] at h0
        change F p n 0 u v 0 = 0; linarith
      have hint : ∫ s in t.val..(0 : ℝ), Real.exp (η * (t.val - s)) *
            avg (compHistP η η (histNonlin p gp n) (w_eq, (a, v)) (clampNeg s)) =
          Real.exp (η * t.val) * (-t.val * avg v) := by
        have hcongr : ∫ s in t.val..(0 : ℝ), Real.exp (η * (t.val - s)) *
              avg (compHistP η η (histNonlin p gp n) (w_eq, (a, v)) (clampNeg s)) =
            ∫ _ in t.val..(0 : ℝ), Real.exp (η * t.val) * avg v := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le t.property] at hs
          rw [compHistP_histNonlin_eval gp n (α := η) (β := η) hη0.le w_eq (q := (a, v)) hv (clampNeg s),
            histNonlin, hcomb_eq,
            gp.hcut_eq n u v hu hv, clampNeg_val_of_nonpos hs.2, avg_smul, avg_add,
            havg_f, zero_add, show avg (proj n v) = avg v by simp [avg, proj_apply],
            ← mul_assoc, ← Real.exp_add, show η * (t.val - s) + η * s = η * t.val by ring]
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hint]; ring
    · ext j
      change Real.exp (η * t.val) * Q u j =
        Real.exp (η * t.val) * (-invLapQ p hL (proj n v) j) +
        (lpOp p hL η hη0 hη1 (compHistP η η (histNonlin p gp n) (w_eq, (a, v))) t).2 j
      by_cases hj : j = 0
      · subst hj
        have h0 := avg_lpOp_snd hL hη0 hη1 (compHistP η η (histNonlin p gp n) (w_eq, (a, v))) t
        change _ = _ + avg _
        rw [h0]; simp [Q_apply, invLapQ_apply]
      · have hμ_pos : 0 < μ p j := mu_pos hL (Nat.pos_of_ne_zero hj)
        have hf_eq : F p n 0 u v j = μ p j * u j := by
          have := hlap j; simp only [lp.coeFn_neg, Pi.neg_apply] at this; linarith
        let f_eq := compHistP η η (histNonlin p gp n) (w_eq, (a, v))
        have hker_int := lpOp_kernel_integrable hη1 f_eq t
        rw [lpOp_apply_snd, lpOpFun2]
        have hpush : (∫ τ in Ici (0 : ℝ), Real.exp (η * τ) • heat p τ (Q (f_eq (clampNeg (t.val - τ))))) j =
            ∫ τ in Ici (0 : ℝ), Real.exp (-μ p j * τ) *
              (Real.exp (η * t.val) * (μ p j * u j + proj n v j)) := by
          change (coordCLM j) (∫ τ in Ici (0 : ℝ), _) = _
          rw [← ContinuousLinearMap.integral_comp_comm (coordCLM j) hker_int]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun τ hτ => ?_
          have hτ0 : 0 ≤ τ := mem_Ici.mp hτ
          have hts : t.val - τ ≤ 0 := by have : t.val ≤ 0 := t.property; linarith
          change (Real.exp (η * τ) • heat p τ (Q (f_eq (clampNeg (t.val - τ))))) j = _
          dsimp only [f_eq]
          rw [compHistP_histNonlin_eval gp n (α := η) (β := η) hη0.le w_eq (q := (a, v)) hv (clampNeg (t.val - τ)),
            histNonlin, hcomb_eq,
            gp.hcut_eq n u v hu hv, clampNeg_val_of_nonpos hts,
            lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, heat_apply p τ hτ0, Q_apply, ite_eq_right hj,
            lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_add, Pi.add_apply, hf_eq]
          calc _ = Real.exp (-μ p j * τ) * ((Real.exp (η * τ) * Real.exp (η * (t.val - τ))) *
                (μ p j * u j + proj n v j)) := by ring
            _ = _ := by rw [← Real.exp_add, show η * τ + η * (t.val - τ) = η * t.val by ring]
        rw [hpush, MeasureTheory.integral_mul_const, MeasureTheory.integral_Ici_eq_integral_Ioi,
          integral_exp_mul_Ioi (a := -μ p j) (by linarith) 0]
        simp only [Q_apply, invLapQ_apply, hj, ↓reduceIte, mul_zero, Real.exp_zero]
        field_simp [hμ_pos.ne']; ring
  have h0 := congrArg (fun x : Hist (ℝ × X) => (x zeroIic).2) (histFix_unique hL gp n (q := (a, v)) hv hη hfix)
  have hw0 : (w_eq zeroIic).2 = Q u := by simp [w_eq, zeroIic, histMk_apply]
  rw [hw0] at h0
  have h0' : Q u = graphFluct p hL gp n a v := h0
  rw [graphU, ← h0']; exact (flat_add_Q_eq havg).symm

end FoldExit.Geometry
