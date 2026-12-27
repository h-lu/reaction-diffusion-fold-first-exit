module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.Bridge
public import Solution.PDE.Mild
public import Solution.PDE.StrongMild
public import Solution.Geometry.Graph
public import Solution.Geometry.FoldBounds
public import Solution.Geometry.FoldChart
public import Solution.Geometry.Fold
public import Solution.Geometry.Reduced
public import Solution.Incoming.Elliptic
public import Solution.Incoming.LinearLower

@[expose] public section

/-! # Coupled PDE Infrastructure, Fluctuation Bounds (4.1), and Strong Velocity

Rank-uniform (`n : ℕ`, including PDE `n = 0`):
- `IncomingParams`, `buildIncomingParams` (uniform joint Lipschitz, small `D_u F`, `hd1_small`, `M_fv`, `C²` box bounds)
- `Q_G_flat_eq_zero_e`, `Q_F_flat_eq_zero_e`
- Fubini-free 1D FTC Gronwall helpers: `gronwall_forcing_exp`, `integral_exp_conv_le`
- `coupled_picard_exist`
- `fluct_bounds` (eq. 4.1, zero `sorry`)
- `coupled_mild_continue_past`, `exists_coupled_run_until`
- `coupled_v_strong_deriv` (two-sided `HasDerivAt` on `Ioo 0 T` + `‖invQCLM p (V_slow t)‖ ≤ ‖v t‖ + ‖G^ε‖`)
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff NNReal

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

/-! ### 1. Uniform incoming parameters and flat `Q`-annihilation -/

structure IncomingParams (p : Model) where
  rp : ReducedParams p
  e_safe : ℝ
  R_inc : ℝ
  R_val : ℝ
  L_F_e : ℝ
  L_G_e : ℝ
  C_Fe : ℝ
  C_Ge : ℝ
  M_fv : ℝ
  M_d1g : ℝ
  M_d1g_1 : ℝ
  M_d1g_2 : ℝ
  he_safe_pos : 0 < e_safe
  hR_inc_pos : 0 < R_inc
  hR_val_pos : 0 < R_val
  hR_inc_le_V : R_inc ≤ rp.V_red
  hR_inc_le_Z : R_inc ≤ rp.Z_red
  hR_inc_le_A : R_inc ≤ rp.A_red
  hR_val_cover : Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * R_inc < R_val
  hL_F_e_ge : 1 ≤ L_F_e
  hL_G_e_ge : 1 ≤ L_G_e
  hC_Fe_pos : 0 < C_Fe
  hC_Ge_pos : 0 < C_Ge
  hM_fv_nn : 0 ≤ M_fv
  hM_d1g_nn : 0 ≤ M_d1g
  hM_d1g_1_nn : 0 ≤ M_d1g_1
  hM_d1g_2_nn : 0 ≤ M_d1g_2
  hsafe_ball : ∀ e ∈ Icc 0 e_safe, ∀ u v : X, ‖u‖ < R_inc → ‖v‖ < R_inc → safe p e u v
  hF_lip : ∀ n : ℕ, ∀ e ∈ Icc 0 e_safe, ∀ u₁ v₁ u₂ v₂ : X,
    ‖u₁‖ < R_inc → ‖v₁‖ < R_inc → ‖u₂‖ < R_inc → ‖v₂‖ < R_inc →
    ‖F p n e u₁ v₁ - F p n e u₂ v₂‖ ≤ L_F_e * max ‖u₁ - u₂‖ ‖v₁ - v₂‖
  hG_lip : ∀ n : ℕ, ∀ e ∈ Icc 0 e_safe, ∀ u₁ v₁ u₂ v₂ : X,
    ‖u₁‖ < R_inc → ‖v₁‖ < R_inc → ‖u₂‖ < R_inc → ‖v₂‖ < R_inc →
    ‖G p n e u₁ v₁ - G p n e u₂ v₂‖ ≤ L_G_e * max ‖u₁ - u₂‖ ‖v₁ - v₂‖
  hF_e_lip : ∀ n : ℕ, ∀ e ∈ Icc 0 e_safe, ∀ u v : X,
    ‖u‖ < R_inc → ‖v‖ < R_inc → ‖F p n e u v - F p n 0 u v‖ ≤ C_Fe * e
  hG_e_lip : ∀ n : ℕ, ∀ e ∈ Icc 0 e_safe, ∀ u v : X,
    ‖u‖ < R_inc → ‖v‖ < R_inc → ‖G p n e u v - G p n 0 u v‖ ≤ C_Ge * e
  hQ_F_u_lip : ∀ n : ℕ, ∀ e ∈ Icc 0 e_safe, ∀ u₁ u₂ v : X,
    ‖u₁‖ < R_inc → ‖u₂‖ < R_inc → ‖v‖ < R_inc → avg u₁ = avg u₂ →
    ‖Q (F p n e u₁ v - F p n e u₂ v)‖ ≤ (μ p 1 / 4) * ‖Q u₁ - Q u₂‖
  hd1_small : ∀ z₁ ∈ Icc (-R_val) R_val, ∀ z₂ ∈ Icc (-R_val) R_val,
    |fderiv ℝ p.f (z₁, z₂, 0) (1, 0, 0)| ≤ μ p 1 / 8
  hFv_bd : ∀ n : ℕ, ∀ a : ℝ, ∀ v : X,
    |a| < R_inc → ‖v‖ < R_inc → ‖graphU p rp.fc.fb.hL rp.fc.fb.gp n a v‖ < R_inc →
    ‖graphFv p rp.fc.fb.hL rp.fc.fb.gp n a v‖ ≤ M_fv
  hd1g_cd : ∀ z₁ ∈ Icc (-R_val) R_val, ∀ z₂ ∈ Icc (-R_val) R_val,
    ContDiffAt ℝ 2 (fun z => fderiv ℝ p.g z (1, 0, 0)) (z₁, z₂, 0)
  hd1g_0 : ∀ z₁ ∈ Icc (-R_val) R_val, ∀ z₂ ∈ Icc (-R_val) R_val,
    |fderiv ℝ p.g (z₁, z₂, 0) (1, 0, 0)| ≤ M_d1g
  hd1g_1 : ∀ z₁ ∈ Icc (-R_val) R_val, ∀ z₂ ∈ Icc (-R_val) R_val,
    ‖fderiv ℝ (fun z => fderiv ℝ p.g z (1, 0, 0)) (z₁, z₂, 0)‖ ≤ M_d1g_1
  hd1g_2 : ∀ z₁ ∈ Icc (-R_val) R_val, ∀ z₂ ∈ Icc (-R_val) R_val,
    ‖fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ p.g z (1, 0, 0))) (z₁, z₂, 0)‖ ≤ M_d1g_2

private lemma proj_F_zero_e (p : Model) (n : ℕ) (e : ℝ) (u v : X) :
    proj n (F p 0 e u v) = F p n e u v := by
  ext j; simp only [F, proj_apply]; by_cases h : n = 0 ∨ j < n <;> simp [h]

private lemma proj_G_zero_e (p : Model) (n : ℕ) (e : ℝ) (u v : X) :
    proj n (G p 0 e u v) = G p n e u v := by
  ext j; simp only [G, proj_apply, lp.coeFn_add, Pi.add_apply, flat_apply, Q_apply]
  by_cases h : n = 0 ∨ j < n
  · simp [h]
  · have hj0 : j ≠ 0 := by rintro rfl; exact h (Or.inr (Nat.pos_of_ne_zero fun hn => h (Or.inl hn)))
    simp [h, hj0]

private lemma d1_f_zero_eq_zero {p : Model} (ha : admissible p) :
    fderiv ℝ p.f (0, 0, 0) (1, 0, 0) = 0 := by
  obtain ⟨_, _, C, hC, hev⟩ := ha
  have hbd : ∀ᶠ t : ℝ in 𝓝 0, |p.H (t, 0, 0)| ≤ C * |t| ^ 3 := by
    have ht : Tendsto (fun t : ℝ => (t, (0 : ℝ), (0 : ℝ))) (𝓝 0) (𝓝 (0, 0, 0)) :=
      continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)
    exact (ht.eventually hev).mono fun t ht' => by simpa using ht'.2 le_rfl
  have h0 : p.H (0, 0, 0) = 0 := by
    have h := hbd.self_of_nhds; simpa [abs_nonpos_iff] using h
  have hder0 : HasDerivAt (fun t : ℝ => p.H (t, 0, 0)) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' (a := fun t : ℝ => C * |t| ^ 2) ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hbd, self_mem_nhdsWithin] with t ht (hne : t ≠ 0)
      rw [Real.norm_eq_abs, zero_add, h0, sub_zero, smul_eq_mul, abs_mul, abs_inv]
      calc |t|⁻¹ * |p.H (t, 0, 0)|
          ≤ |t|⁻¹ * (C * |t| ^ 3) := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (abs_nonneg t))
        _ = C * |t| ^ 2 := by have hta : |t| ≠ 0 := abs_ne_zero.mpr hne; field_simp [hta]
    · have hc : ContinuousAt (fun t : ℝ => C * |t| ^ 2) 0 :=
        continuousAt_const.mul (continuous_abs.continuousAt.pow 2)
      have h0_t := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa using h0_t
  have hf_u : HasDerivAt (fun t : ℝ => p.f (t, 0, 0)) (fderiv ℝ p.f (0, 0, 0) (1, 0, 0)) 0 := by
    have hd : HasFDerivAt p.f (fderiv ℝ p.f (0, 0, 0)) (0, 0, 0) :=
      ((contDiffAt_f_reaction hev.self_of_nhds.1.1).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))
  have hf_u' : HasDerivAt (fun t : ℝ => t ^ 2 - 0 + p.H (t, 0, 0)) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - (0 : ℝ)) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).sub_const (0 : ℝ)
    exact (h1.fun_add hder0).congr_deriv (by ring)
  exact hf_u.unique hf_u'

private lemma compact_box_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContinuousOn f K) :
    ∃ M ≥ (0 : ℝ), ∀ x ∈ K, ‖f x‖ ≤ M := by
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne hf.norm
    exact ⟨‖f x₀‖, norm_nonneg _, fun x hx => hmax hx⟩
  · exact ⟨0, le_rfl, fun x hx => absurd ⟨x, hx⟩ hne⟩

private lemma exists_safe_ball_zero {p : Model} (hL : 0 < p.L) {r_reg : ℝ} (hr_reg : 0 < r_reg)
    (hreg_ball : ∀ z : ℝ × ℝ × ℝ, ‖z‖ ≤ r_reg → regular p z) :
    ∃ r > (0 : ℝ), ∀ z : ℝ × X × X, |z.1| < r → ‖z.2.1‖ < r → ‖z.2.2‖ < r → safe p z.1 z.2.1 z.2.2 := by
  have hK_val : 0 < Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) := by
    have h0 : 0 < ∑' j : ℕ, (q p j)⁻¹ := by
      have := (summable_inv_q hL).le_tsum 0 fun _ _ => inv_nonneg.mpr (q_pos p _).le
      simp only [q_zero, inv_one] at this; linarith
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr h0)
  set δ := r_reg / (2 * (Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) + 1))
  refine ⟨δ, by positivity, fun z he_lt hu_lt hv_lt => ?_⟩
  have hval_le : ∀ (w : X), ‖w‖ < δ → ∀ x, |value p w x| ≤ r_reg := fun w hw x =>
    (value_abs_le hL w x).trans (by
      have h1 : Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * δ ≤ r_reg / 2 := by
        dsimp only [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hK_val]
      nlinarith [hK_val])
  have he_le : |z.1| ≤ r_reg := by
    have : δ ≤ r_reg := by dsimp only [δ]; rw [div_le_iff₀ (by positivity)]; nlinarith [hK_val]
    linarith
  have hreg_x : ∀ x ∈ domK p, regular p (value p z.2.1 x, value p z.2.2 x, z.1) := fun x _ =>
    hreg_ball _ (max_le (hval_le _ hu_lt x) (max_le (hval_le _ hv_lt x) he_le))
  exact ⟨hreg_x,
    (pointwise_eq_reconCLM hL fun x hx => (contDiffAt_f_reaction (hreg_x x hx).1).of_le (by simp)).1,
    (pointwise_eq_reconCLM hL fun x hx => (hreg_x x hx).2.of_le (by simp)).1⟩

private lemma exists_DuF_small_ball {p : Model} (ha : admissible p) (hs0 : safe p 0 0 0) :
    ∃ r > (0 : ℝ), ∀ q : ℝ × X × X, |q.1| < r → ‖q.2.1‖ < r → ‖q.2.2‖ < r →
      ‖(fderiv ℝ (fun q' : ℝ × X × X => F p 0 q'.1 q'.2.1 q'.2.2) q).comp
        ((0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] X)))‖ ≤ μ p 1 / 4 := by
  have hL : 0 < p.L := ha.1
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hF_cd : ContDiffAt ℝ ∞ (fun q : ℝ × X × X => F p 0 q.1 q.2.1 q.2.2) (0, 0, 0) :=
    contDiffAt_F hL 0 hs0
  have hDuF0 : ‖fderiv ℝ (fun u' => F p 0 0 u' 0) 0‖ = 0 := by
    have h0 : fderiv ℝ (fun u' => F p 0 0 u' 0) 0 = 0 := by
      ext y j; rw [fderiv_F_u hL 0 hs0]; simp only [proj_zero, zero_apply, lp.coeFn_zero]
      have h1 : ∀ x : ℝ, (fun z => fderiv ℝ p.f z (1, 0, 0)) (value p 0 x, value p 0 x, 0) * value p y x = 0 :=
        fun x => by simp [value_zero, d1_f_zero_eq_zero ha]
      have hmem0 : Memℓp (analysis p fun _ => (0 : ℝ)) 2 := by
        have heq : analysis p (fun _ => (0 : ℝ)) = fun _ => 0 := funext fun _ => by simp [analysis]
        rw [heq, memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]; simp
      change (bundle (analysis p fun x => fderiv ℝ p.f (value p 0 x, value p 0 x, 0) (1, 0, 0) * value p y x)) j = 0
      simp_rw [h1]; rw [bundle_apply_of_mem hmem0 j]; simp [analysis]
    rw [h0, norm_zero]
  have hDuF_cont : ContinuousAt (fun q : ℝ × X × X =>
      (fderiv ℝ (fun q' : ℝ × X × X => F p 0 q'.1 q'.2.1 q'.2.2) q).comp
        ((0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] X)))) (0, 0, 0) :=
    ((hF_cd.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt).clm_comp continuousAt_const
  have hDuF_0_eq : (fderiv ℝ (fun q' : ℝ × X × X => F p 0 q'.1 q'.2.1 q'.2.2) (0, 0, 0)).comp
      ((0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] X))) =
      fderiv ℝ (fun u' => F p 0 0 u' 0) 0 := by
    have hin : HasFDerivAt (fun u' : X => ((0 : ℝ), u', (0 : X)))
        ((0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] X))) 0 :=
      (hasFDerivAt_const (0 : ℝ) 0).prodMk ((hasFDerivAt_id 0).prodMk (hasFDerivAt_const (0 : X) 0))
    have hc := HasFDerivAt.comp (g := fun q' : ℝ × X × X => F p 0 q'.1 q'.2.1 q'.2.2)
      (f := fun u' : X => ((0 : ℝ), u', (0 : X))) 0
      (hF_cd.differentiableAt (by simp)).hasFDerivAt hin
    exact hc.fderiv.symm
  have hlt : ‖(fderiv ℝ (fun q' : ℝ × X × X => F p 0 q'.1 q'.2.1 q'.2.2) (0, 0, 0)).comp
      ((0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] X)))‖ < μ p 1 / 4 := by
    rw [hDuF_0_eq, hDuF0]; positivity
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((continuous_norm.continuousAt.comp hDuF_cont).eventually (gt_mem_nhds hlt))
  refine ⟨r, hr, fun q he hu hv => (hball ?_).le⟩
  rw [Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right, dist_zero_right, Real.norm_eq_abs]
  exact max_lt he (max_lt hu hv)

private lemma norm_graphFv_le_of_lip {p : Model} (hL : 0 < p.L) {n : ℕ} {e_safe R_inc L_F : ℝ}
    {gp : GraphParams p} {a : ℝ} {v : X}
    (he0 : 0 ∈ Icc 0 e_safe) (hv : ‖v‖ < R_inc) (hu : ‖graphU p hL gp n a v‖ < R_inc)
    (hsafe : ∀ e ∈ Icc 0 e_safe, ∀ u' v' : X, ‖u'‖ < R_inc → ‖v'‖ < R_inc → safe p e u' v')
    (hlip : ∀ v' : X, ‖v'‖ < R_inc → ‖F p 0 0 (graphU p hL gp n a v) v' - F p 0 0 (graphU p hL gp n a v) v‖ ≤
      L_F * ‖v' - v‖) :
    ‖graphFv p hL gp n a v‖ ≤ L_F := by
  set u := graphU p hL gp n a v
  have hs_u : safe p 0 u v := hsafe 0 he0 u v hu hv
  have hfv_eq : graphFv p hL gp n a v = fderiv ℝ (fun v' => F p 0 0 u v') v (flat 1) := by
    rw [fderiv_F_v hL 0 hs_u, proj_zero]
    change bundle (pointwise p (fun z => fderiv ℝ p.f z (0, 1, 0)) 0 u v) = _
    congr 1; funext j; unfold pointwise analysis; congr 1; congr 1
    exact intervalIntegral.integral_congr fun x _ => by simp only [Spectral.value_flat, mul_one]; rfl
  rw [hfv_eq]
  have hd_v : DifferentiableAt ℝ (fun v' => F p 0 0 u v') v :=
    ((contDiffAt_F hL 0 hs_u).comp v
      ((contDiffAt_const (c := (0 : ℝ))).prodMk
        ((contDiffAt_const (c := u)).prodMk contDiffAt_id))).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => F p 0 0 u (v + t • flat 1))
      (fderiv ℝ (fun v' => F p 0 0 u v') v (flat 1)) 0 := by
    have hv0 : HasFDerivAt (fun v' => F p 0 0 u v') (fderiv ℝ (fun v' => F p 0 0 u v') v)
        (v + (0 : ℝ) • flat 1) := by rw [zero_smul, add_zero]; exact hd_v.hasFDerivAt
    have hpt : HasDerivAt (fun t : ℝ => v + t • flat 1) (flat 1) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const (flat 1)).const_add v
      simpa using h
    have h := hv0.comp_hasDerivAt (0 : ℝ) hpt
    exact h
  have hlip_ev : ∀ᶠ t : ℝ in 𝓝 0,
      ‖F p 0 0 u (v + t • flat 1) - F p 0 0 u v‖ ≤ L_F * |t| := by
    have hv0 : ContinuousAt (fun t : ℝ => ‖v + t • flat 1‖) 0 :=
      continuous_norm.continuousAt.comp (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    have hlt0 : ‖v + (0 : ℝ) • flat 1‖ < R_inc := by rw [zero_smul, add_zero]; exact hv
    filter_upwards [hv0.eventually (gt_mem_nhds hlt0)] with t ht
    refine (hlip _ ht).trans_eq ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, Spectral.norm_flat, abs_one, mul_one]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp hline).bound hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (ho.and hlip_ev)
  have hmem : dist (δ / 2) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
  obtain ⟨h1, h2⟩ := hball hmem
  have hdp : 0 < δ / 2 := half_pos hδ
  simp only [zero_smul, add_zero, zero_add, Real.norm_eq_abs, abs_of_pos hdp] at h1 h2
  have htri := norm_sub_le (F p 0 0 u (v + (δ / 2) • flat 1) - F p 0 0 u v)
    (F p 0 0 u (v + (δ / 2) • flat 1) - F p 0 0 u v - (δ / 2) • fderiv ℝ (fun v' => F p 0 0 u v') v (flat 1))
  rw [show (F p 0 0 u (v + (δ / 2) • flat 1) - F p 0 0 u v) -
      (F p 0 0 u (v + (δ / 2) • flat 1) - F p 0 0 u v - (δ / 2) • fderiv ℝ (fun v' => F p 0 0 u v') v (flat 1)) =
      (δ / 2) • fderiv ℝ (fun v' => F p 0 0 u v') v (flat 1) by abel,
    norm_smul, Real.norm_eq_abs, abs_of_pos hdp] at htri
  exact le_of_mul_le_mul_left (by linarith : (δ / 2) * ‖fderiv ℝ (fun v' => F p 0 0 u v') v (flat 1)‖ ≤
    (δ / 2) * (L_F + ε)) hdp

private def buildIncomingParamsFrom {p : Model} (ha : admissible p) (rp : ReducedParams p) :
    IncomingParams p :=
  have hL : 0 < p.L := ha.1
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hev_reg : ∃ r > (0 : ℝ), ∀ z : ℝ × ℝ × ℝ, ‖z‖ ≤ r → regular p z := by
    obtain ⟨_, _, _, _, hev⟩ := ha
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hev.mono fun _ h => h.1)
    exact ⟨r / 2, by positivity, fun z hz => hball (by rw [dist_zero_right]; linarith)⟩
  let r_reg := hev_reg.choose
  have hr_reg : 0 < r_reg := hev_reg.choose_spec.1
  have hreg_ball : ∀ z : ℝ × ℝ × ℝ, ‖z‖ ≤ r_reg → regular p z := hev_reg.choose_spec.2
  have hreg0 : regular p (0, 0, 0) := hreg_ball (0, 0, 0) (by simp [hr_reg.le])
  have hd1f_ev : ∃ r > (0 : ℝ), ∀ z : ℝ × ℝ × ℝ, ‖z‖ < r → |fderiv ℝ p.f z (1, 0, 0)| ≤ μ p 1 / 8 := by
    have hd1f_cont : ContinuousAt (fun z : ℝ × ℝ × ℝ => fderiv ℝ p.f z (1, 0, 0)) (0, 0, 0) :=
      ((contDiffAt_f_reaction hreg0.1).fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.clm_apply continuousAt_const
    have h0 := d1_f_zero_eq_zero ha
    have h := (continuous_abs.continuousAt.comp hd1f_cont).eventually
      (gt_mem_nhds (by rw [h0, abs_zero]; positivity : |fderiv ℝ p.f (0, 0, 0) (1, 0, 0)| < μ p 1 / 8))
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp h
    exact ⟨r, hr, fun z hz => (hb (by rw [dist_eq_norm, show z - (0, 0, 0) = z from sub_zero z]; exact hz)).le⟩
  let r_d1 := min r_reg (hd1f_ev.choose / 2)
  have hr_d1_pos : 0 < r_d1 := lt_min hr_reg (half_pos hd1f_ev.choose_spec.1)
  have hs0 : safe p 0 0 0 := by
    refine ⟨fun x _ => by simpa [value_zero] using hreg0, ?_, ?_⟩
    · exact (pointwise_eq_reconCLM hL fun _ _ => by simpa [value_zero] using (contDiffAt_f_reaction hreg0.1).of_le (by simp)).1
    · exact (pointwise_eq_reconCLM hL fun _ _ => by simpa [value_zero] using hreg0.2.of_le (by simp)).1
  have hFj := F_locallyLipschitz_joint hL 0 hs0
  have hGj := G_locallyLipschitz_joint hL 0 hs0
  let KF : ℝ≥0 := hFj.choose; let UF := hFj.choose_spec.choose; have hUF := hFj.choose_spec.choose_spec
  let KG : ℝ≥0 := hGj.choose; let UG := hGj.choose_spec.choose; have hUG := hGj.choose_spec.choose_spec
  have hUF_ex := Metric.eventually_nhds_iff.mp hUF.1
  have hUG_ex := Metric.eventually_nhds_iff.mp hUG.1
  have hr_Du_ex := exists_DuF_small_ball ha hs0
  have hr_s_ex := exists_safe_ball_zero hL hr_reg hreg_ball
  let C_sob := Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)
  have hC_sob_pos : 0 < C_sob := by
    have h0 : 0 < ∑' j : ℕ, (q p j)⁻¹ := by
      have := (summable_inv_q hL).le_tsum 0 fun _ _ => inv_nonneg.mpr (q_pos p _).le
      simp only [q_zero, inv_one] at this; linarith
    positivity
  let rF := hUF_ex.choose; have hrF : 0 < rF := hUF_ex.choose_spec.1
  let rG := hUG_ex.choose; have hrG : 0 < rG := hUG_ex.choose_spec.1
  let rDu := hr_Du_ex.choose; have hrDu : 0 < rDu := hr_Du_ex.choose_spec.1
  let rS := hr_s_ex.choose; have hrS : 0 < rS := hr_s_ex.choose_spec.1
  let e_safe := min (min (rF / 2) (rG / 2)) (min (rDu / 2) (rS / 2))
  have he_safe_pos : 0 < e_safe :=
    lt_min (lt_min (half_pos hrF) (half_pos hrG)) (lt_min (half_pos hrDu) (half_pos hrS))
  let R_val := r_d1
  let R_inc := min (min (min rp.V_red rp.Z_red) rp.A_red) (min e_safe (R_val / (2 * C_sob)))
  have hR_inc_pos : 0 < R_inc :=
    lt_min (lt_min (lt_min rp.hV_red_pos rp.hZ_red_pos) rp.hA_red_pos)
      (lt_min he_safe_pos (div_pos hr_d1_pos (mul_pos two_pos hC_sob_pos)))
  let K_box : Set (ℝ × ℝ × ℝ) := Icc (-R_val) R_val ×ˢ (Icc (-R_val) R_val ×ˢ {(0 : ℝ)})
  have hK_cpt : IsCompact K_box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hK_reg : ∀ z ∈ K_box, regular p z := fun z hz =>
    hreg_ball z (by
      have h1 : |z.1| ≤ R_val := abs_le.mpr hz.1
      have h2 : |z.2.1| ≤ R_val := abs_le.mpr hz.2.1
      have h3 : z.2.2 = 0 := hz.2.2
      change max |z.1| (max |z.2.1| |z.2.2|) ≤ r_reg
      have hrv : R_val ≤ r_reg := min_le_left _ _
      rw [h3, abs_zero]; exact max_le (h1.trans hrv) (max_le (h2.trans hrv) hr_reg.le))
  let d1g : Reaction := fun z => fderiv ℝ p.g z (1, 0, 0)
  have hd1g_cd_box : ∀ z ∈ K_box, ContDiffAt ℝ 2 d1g z := fun z hz =>
    (((hK_reg z hz).2.fderiv_right (by simp : (2 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const)
  have hb0 := compact_box_bound hK_cpt (f := d1g) fun z hz => (hd1g_cd_box z hz).continuousAt.continuousWithinAt
  have hb1 := compact_box_bound hK_cpt (f := fderiv ℝ d1g) fun z hz =>
    ((hd1g_cd_box z hz).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt.continuousWithinAt
  have hb2 := compact_box_bound hK_cpt (f := fderiv ℝ (fderiv ℝ d1g)) fun z hz =>
    (((hd1g_cd_box z hz).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_right
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.continuousWithinAt
  have hR_le_e : R_inc ≤ e_safe := (min_le_right _ _).trans (min_le_left _ _)
  have hR_le_val : R_inc ≤ R_val / (2 * C_sob) := (min_le_right _ _).trans (min_le_right _ _)
  have he_le_rF : e_safe ≤ rF / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have he_le_rG : e_safe ≤ rG / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have he_le_rDu : e_safe ≤ rDu / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have he_le_rS : e_safe ≤ rS / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hmem_box : ∀ (u v : X), ‖u‖ < R_inc → ‖v‖ < R_inc →
      ∀ x, (value p u x, value p v x, (0 : ℝ)) ∈ K_box := fun u v hu hv x => by
    have hK0 : Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) ≤ C_sob := by
      dsimp only [C_sob]
      have : 1 ≤ 1 + (μ p 1)⁻¹ := by linarith [inv_pos.mpr hμ1]
      calc _ = Real.sqrt 2 * 1 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) := by ring
        _ ≤ _ := by gcongr
    have hbd : ∀ w : X, ‖w‖ < R_inc → |value p w x| ≤ R_val := fun w hw =>
      (value_abs_le hL w x).trans (by
        calc _ ≤ C_sob * ‖w‖ := mul_le_mul_of_nonneg_right hK0 (norm_nonneg w)
          _ ≤ C_sob * (R_val / (2 * C_sob)) := mul_le_mul_of_nonneg_left (hw.le.trans hR_le_val) hC_sob_pos.le
          _ = R_val / 2 := by field_simp [hC_sob_pos.ne']
          _ ≤ R_val := by linarith)
    exact ⟨abs_le.mp (hbd u hu), abs_le.mp (hbd v hv), rfl⟩
  have hball_U : ∀ e ∈ Icc 0 e_safe, ∀ u v : X, ‖u‖ < R_inc → ‖v‖ < R_inc →
      (e, u, v) ∈ UF ∧ (e, u, v) ∈ UG := fun e he u v hu hv => by
    refine ⟨hUF_ex.choose_spec.2 ?_, hUG_ex.choose_spec.2 ?_⟩
    · rw [Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right, dist_zero_right, Real.norm_eq_abs]
      exact max_lt (by rw [abs_of_nonneg he.1]; linarith [he.2, he_le_rF, hrF])
        (max_lt (by linarith [hu, hR_le_e, he_le_rF, hrF]) (by linarith [hv, hR_le_e, he_le_rF, hrF]))
    · rw [Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right, dist_zero_right, Real.norm_eq_abs]
      exact max_lt (by rw [abs_of_nonneg he.1]; linarith [he.2, he_le_rG, hrG])
        (max_lt (by linarith [hu, hR_le_e, he_le_rG, hrG]) (by linarith [hv, hR_le_e, he_le_rG, hrG]))
  have hsafe_all : ∀ e ∈ Icc 0 e_safe, ∀ u v : X, ‖u‖ < R_inc → ‖v‖ < R_inc → safe p e u v :=
    fun e he u v hu hv =>
      hr_s_ex.choose_spec.2 (e, u, v)
        (by rw [abs_of_nonneg he.1]; linarith [he.2, he_le_rS, hrS])
        (by linarith [hu, hR_le_e, he_le_rS, hrS])
        (by linarith [hv, hR_le_e, he_le_rS, hrS])
  let L_F_e := max (KF : ℝ) 1
  let L_G_e := max (KG : ℝ) 1
  { rp := rp, e_safe := e_safe, R_inc := R_inc, R_val := R_val
    L_F_e := L_F_e, L_G_e := L_G_e
    C_Fe := L_F_e, C_Ge := L_G_e
    M_fv := L_F_e, M_d1g := hb0.choose, M_d1g_1 := hb1.choose, M_d1g_2 := hb2.choose
    he_safe_pos := he_safe_pos, hR_inc_pos := hR_inc_pos, hR_val_pos := hr_d1_pos
    hR_inc_le_V := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    hR_inc_le_Z := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    hR_inc_le_A := (min_le_left _ _).trans (min_le_right _ _)
    hR_val_cover := by
      calc C_sob * R_inc ≤ C_sob * (R_val / (2 * C_sob)) := mul_le_mul_of_nonneg_left hR_le_val hC_sob_pos.le
        _ = R_val / 2 := by field_simp [hC_sob_pos.ne']
        _ < R_val := by linarith
    hL_F_e_ge := le_max_right _ _, hL_G_e_ge := le_max_right _ _
    hC_Fe_pos := lt_of_lt_of_le one_pos (le_max_right _ _)
    hC_Ge_pos := lt_of_lt_of_le one_pos (le_max_right _ _)
    hM_fv_nn := by positivity
    hM_d1g_nn := hb0.choose_spec.1, hM_d1g_1_nn := hb1.choose_spec.1, hM_d1g_2_nn := hb2.choose_spec.1
    hsafe_ball := hsafe_all
    hF_lip := fun n e he u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ => by
      have hl := hUF.2.dist_le_mul (e, u₁, v₁) (hball_U e he u₁ v₁ hu₁ hv₁).1 (e, u₂, v₂) (hball_U e he u₂ v₂ hu₂ hv₂).1
      rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def] at hl
      have heq : F p n e u₁ v₁ - F p n e u₂ v₂ = proj n (F p 0 e u₁ v₁ - F p 0 e u₂ v₂) := by
        rw [← projCLM_eq_proj, map_sub, projCLM_eq_proj, projCLM_eq_proj, proj_F_zero_e, proj_F_zero_e]
      rw [heq]; refine (norm_proj_le n _).trans (hl.trans ?_)
      simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_eq_right (le_max_of_le_left (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_of_le_left (norm_nonneg _))
    hG_lip := fun n e he u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ => by
      have hl := hUG.2.dist_le_mul (e, u₁, v₁) (hball_U e he u₁ v₁ hu₁ hv₁).2 (e, u₂, v₂) (hball_U e he u₂ v₂ hu₂ hv₂).2
      rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def] at hl
      have heq : G p n e u₁ v₁ - G p n e u₂ v₂ = proj n (G p 0 e u₁ v₁ - G p 0 e u₂ v₂) := by
        rw [← projCLM_eq_proj, map_sub, projCLM_eq_proj, projCLM_eq_proj, proj_G_zero_e, proj_G_zero_e]
      rw [heq]; refine (norm_proj_le n _).trans (hl.trans ?_)
      simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_eq_right (le_max_of_le_left (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_of_le_left (norm_nonneg _))
    hF_e_lip := fun n e he u v hu hv => by
      have h0e : (0 : ℝ) ∈ Icc 0 e_safe := ⟨le_rfl, he_safe_pos.le⟩
      have hl := hUF.2.dist_le_mul (e, u, v) (hball_U e he u v hu hv).1 (0, u, v) (hball_U 0 h0e u v hu hv).1
      rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def] at hl
      have heq : F p n e u v - F p n 0 u v = proj n (F p 0 e u v - F p 0 0 u v) := by
        rw [← projCLM_eq_proj, map_sub, projCLM_eq_proj, projCLM_eq_proj, proj_F_zero_e, proj_F_zero_e]
      rw [heq]; refine (norm_proj_le n _).trans (hl.trans ?_)
      have hdn : ‖(e, u, v) - (0, u, v)‖ = e := by
        rw [show (e, u, v) - (0, u, v) = (e, ((0 : X), (0 : X))) by ext <;> simp,
          Prod.norm_def, Prod.norm_def, norm_zero, max_self, Real.norm_eq_abs,
          abs_of_nonneg he.1, max_eq_left he.1]
      change (KF : ℝ) * ‖(e, u, v) - (0, u, v)‖ ≤ L_F_e * e
      rw [hdn]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) he.1
    hG_e_lip := fun n e he u v hu hv => by
      have h0e : (0 : ℝ) ∈ Icc 0 e_safe := ⟨le_rfl, he_safe_pos.le⟩
      have hl := hUG.2.dist_le_mul (e, u, v) (hball_U e he u v hu hv).2 (0, u, v) (hball_U 0 h0e u v hu hv).2
      rw [dist_eq_norm, dist_eq_norm] at hl
      have heq : G p n e u v - G p n 0 u v = proj n (G p 0 e u v - G p 0 0 u v) := by
        rw [← projCLM_eq_proj, map_sub, projCLM_eq_proj, projCLM_eq_proj, proj_G_zero_e, proj_G_zero_e]
      rw [heq]; refine (norm_proj_le n _).trans (hl.trans ?_)
      have hdn : ‖(e, u, v) - (0, u, v)‖ = e := by
        rw [show (e, u, v) - (0, u, v) = (e, ((0 : X), (0 : X))) by ext <;> simp,
          Prod.norm_def, Prod.norm_def, norm_zero, max_self, Real.norm_eq_abs,
          abs_of_nonneg he.1, max_eq_left he.1]
      change (KG : ℝ) * ‖(e, u, v) - (0, u, v)‖ ≤ L_G_e * e
      rw [hdn]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) he.1
    hQ_F_u_lip := fun n e he u₁ u₂ v hu₁ hu₂ hv havg => by
      have hdiff_eq : u₁ - u₂ = Q u₁ - Q u₂ := by
        rw [Q, Q, havg]; abel
      have hnt_of : ∀ t ∈ Icc (0 : ℝ) 1, ‖u₂ + t • (u₁ - u₂)‖ < R_inc := fun t ht => by
        have : u₂ + t • (u₁ - u₂) = (1 - t) • u₂ + t • u₁ := by module
        rw [this]
        have htri : ‖(1 - t) • u₂ + t • u₁‖ ≤ (1 - t) * ‖u₂‖ + t * ‖u₁‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1])
        refine htri.trans_lt ?_
        rcases eq_or_lt_of_le ht.1 with rfl | htp
        · simpa using hu₂
        · nlinarith [ht.2, htp, hu₁, hu₂]
      have hseg_d : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => F p 0 e (u₂ + s • (u₁ - u₂)) v)
            ((fderiv ℝ (fun q' : ℝ × X × X => F p 0 q'.1 q'.2.1 q'.2.2) (e, u₂ + t • (u₁ - u₂), v)).comp
              ((0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] X))) (u₁ - u₂)) t := fun t ht => by
        have hd_t : HasFDerivAt (fun q' : ℝ × X × X => F p 0 q'.1 q'.2.1 q'.2.2)
            (fderiv ℝ (fun q' : ℝ × X × X => F p 0 q'.1 q'.2.1 q'.2.2) (e, u₂ + t • (u₁ - u₂), v))
            (e, u₂ + t • (u₁ - u₂), v) :=
          ((contDiffAt_F hL 0 (hsafe_all e he _ v (hnt_of t ht) hv)).differentiableAt (by simp)).hasFDerivAt
        have hmid : HasDerivAt (fun s : ℝ => u₂ + s • (u₁ - u₂)) (u₁ - u₂) t := by
          have := ((hasDerivAt_id t).smul_const (u₁ - u₂)).const_add u₂
          simpa using this
        have hline : HasDerivAt (fun s : ℝ => (e, u₂ + s • (u₁ - u₂), v)) ((0 : ℝ), u₁ - u₂, (0 : X)) t :=
          (hasDerivAt_const t e).prodMk (hmid.prodMk (hasDerivAt_const t v))
        have hres := hd_t.comp_hasDerivAt t hline
        exact hres.congr_deriv (by simp)
      have hseg_bd : ∀ t ∈ Icc (0 : ℝ) 1,
          ‖(fderiv ℝ (fun q' : ℝ × X × X => F p 0 q'.1 q'.2.1 q'.2.2) (e, u₂ + t • (u₁ - u₂), v)).comp
            ((0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] X))) (u₁ - u₂)‖ ≤
            (μ p 1 / 4) * ‖u₁ - u₂‖ := fun t ht => by
        have hnt := hnt_of t ht
        have hT := hr_Du_ex.choose_spec.2 (e, u₂ + t • (u₁ - u₂), v)
          (by rw [abs_of_nonneg he.1]; linarith [he.2, he_le_rDu, hrDu])
          (by linarith [hnt, hR_le_e, he_le_rDu, hrDu]) (by linarith [hv, hR_le_e, he_le_rDu, hrDu])
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
      have hm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => (hseg_d t ht).hasDerivWithinAt) hseg_bd
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      simp only [zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, norm_one, mul_one] at hm
      have heq : F p n e u₁ v - F p n e u₂ v = proj n (F p 0 e u₁ v - F p 0 e u₂ v) := by
        rw [← projCLM_eq_proj, map_sub, projCLM_eq_proj, projCLM_eq_proj, proj_F_zero_e, proj_F_zero_e]
      rw [heq]; exact (norm_Q_le _).trans ((norm_proj_le n _).trans (by rwa [hdiff_eq] at hm))
    hd1_small := fun z₁ hz₁ z₂ hz₂ =>
      hd1f_ev.choose_spec.2 (z₁, z₂, 0) (by
        have h1 : |z₁| ≤ r_d1 := abs_le.mpr hz₁
        have h2 : |z₂| ≤ r_d1 := abs_le.mpr hz₂
        change max |z₁| (max |z₂| |(0 : ℝ)|) < hd1f_ev.choose
        rw [abs_zero]
        have hle : r_d1 ≤ hd1f_ev.choose / 2 := min_le_right _ _
        exact max_lt (by linarith [hd1f_ev.choose_spec.1])
          (max_lt (by linarith [hd1f_ev.choose_spec.1]) (by linarith [hd1f_ev.choose_spec.1])))
    hFv_bd := fun n a v _ hv hu =>
      norm_graphFv_le_of_lip hL ⟨le_rfl, he_safe_pos.le⟩ hv hu hsafe_all fun v' hv' => by
        have h0e : (0 : ℝ) ∈ Icc 0 e_safe := ⟨le_rfl, he_safe_pos.le⟩
        have hl := hUF.2.dist_le_mul (0, graphU p rp.fc.fb.hL rp.fc.fb.gp n a v, v')
          (hball_U 0 h0e _ v' hu hv').1
          (0, graphU p rp.fc.fb.hL rp.fc.fb.gp n a v, v) (hball_U 0 h0e _ v hu hv).1
        rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def] at hl
        simp only [Prod.mk_sub_mk, sub_self, norm_zero, max_eq_right (norm_nonneg _)] at hl
        exact hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    hd1g_cd := fun z₁ hz₁ z₂ hz₂ => hd1g_cd_box _ ⟨hz₁, hz₂, rfl⟩
    hd1g_0 := fun z₁ hz₁ z₂ hz₂ => hb0.choose_spec.2 _ ⟨hz₁, hz₂, rfl⟩
    hd1g_1 := fun z₁ hz₁ z₂ hz₂ => hb1.choose_spec.2 _ ⟨hz₁, hz₂, rfl⟩
    hd1g_2 := fun z₁ hz₁ z₂ hz₂ => hb2.choose_spec.2 _ ⟨hz₁, hz₂, rfl⟩ }

@[no_expose] def buildIncomingParams {p : Model} (ha : admissible p) : IncomingParams p :=
  buildIncomingParamsFrom ha (buildReducedParams ha)

lemma Q_G_flat_eq_zero_e {p : Model} (hL : 0 < p.L) (n : ℕ) (e a b : ℝ) :
    Q (G p n e (flat a) (flat b)) = 0 := by
  ext j; rw [Q_apply]; by_cases hj : j = 0
  · subst hj; simp
  · simp only [hj, ↓reduceIte, G, lp.coeFn_add, Pi.add_apply, flat_apply, zero_add, proj_apply]
    by_cases h : n = 0 ∨ j < n
    · rw [ite_eq_left h, Q_apply, ite_eq_right hj]
      by_cases hm : Memℓp (pointwise p p.g e (flat a) (flat b)) 2
      · rw [bundle_apply_of_mem hm j]
        change Real.sqrt (q p j) * (∫ x in -(p.L / 2)..(p.L / 2),
          p.g (value p (flat a) x, value p (flat b) x, e) * mode p j x) / p.L = 0
        simp_rw [Spectral.value_flat, intervalIntegral.integral_const_mul]
        have h0 := integral_mode_mul_mode hL j 0
        simp_rw [mode_zero, mul_one] at h0; rw [ite_eq_right hj] at h0
        have hint : ∫ x in -(p.L / 2)..(p.L / 2), mode p j x = 0 := by
          have := congrArg (· * p.L) h0; simpa [div_mul_cancel₀ _ hL.ne'] using this
        rw [hint, mul_zero, mul_zero, zero_div]
      · simp [bundle, dite_eq_right hm]
    · rw [ite_eq_right h]; simp

lemma Q_F_flat_eq_zero_e {p : Model} (hL : 0 < p.L) (n : ℕ) (e a b : ℝ) :
    Q (F p n e (flat a) (flat b)) = 0 := by
  ext j; rw [Q_apply]; by_cases hj : j = 0
  · subst hj; simp
  · simp only [hj, ↓reduceIte, F, proj_apply]
    by_cases h : n = 0 ∨ j < n
    · rw [ite_eq_left h]
      by_cases hm : Memℓp (pointwise p p.f e (flat a) (flat b)) 2
      · rw [bundle_apply_of_mem hm j]
        change Real.sqrt (q p j) * (∫ x in -(p.L / 2)..(p.L / 2),
          p.f (value p (flat a) x, value p (flat b) x, e) * mode p j x) / p.L = 0
        simp_rw [Spectral.value_flat, intervalIntegral.integral_const_mul]
        have h0 := integral_mode_mul_mode hL j 0
        simp_rw [mode_zero, mul_one] at h0; rw [ite_eq_right hj] at h0
        have hint : ∫ x in -(p.L / 2)..(p.L / 2), mode p j x = 0 := by
          have := congrArg (· * p.L) h0; simpa [div_mul_cancel₀ _ hL.ne'] using this
        rw [hint, mul_zero, mul_zero, zero_div]
      · simp [bundle, dite_eq_right hm]
    · rw [ite_eq_right h]; simp

/-! ### 2. Fubini-free 1D FTC Gronwall helpers -/

private lemma hasDerivAt_primitive_Ioo {f : ℝ → ℝ} {a b t : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ r in a..s, f r) (f t) t := by
  have hi : IntervalIntegrable f volume a t := (hf.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hmeas : StronglyMeasurableAtFilter f (𝓝 t) volume := by
    have h := (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
      (μ := volume) isOpen_Ioo.measurableSet t
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht)] at h
  exact intervalIntegral.integral_hasDerivAt_right hi hmeas (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))

private lemma continuousOn_primitive_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun s => ∫ r in a..s, f r) (Icc a b) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (show IntegrableOn f (uIcc a b) volume by rw [uIcc_of_le hab]; exact hf.integrableOn_Icc)
  rwa [uIcc_of_le hab] at h

lemma gronwall_forcing_exp {u g : ℝ → ℝ} {a b A K : ℝ} (hab : a ≤ b) (hK : 0 < K)
    (hu : ContinuousOn u (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hle : ∀ t ∈ Icc a b, u t ≤ A + (∫ s in a..t, g s) + K * ∫ s in a..t, u s) :
    ∀ t ∈ Icc a b, u t ≤ Real.exp (K * (t - a)) * A + ∫ s in a..t, Real.exp (K * (t - s)) * g s := by
  let H : ℝ → ℝ := fun t => A + (∫ s in a..t, g s) + K * ∫ s in a..t, u s
  let W : ℝ → ℝ := fun t => Real.exp (-K * t) * H t
  have hH_d : ∀ t ∈ Ioo a b, HasDerivAt H (g t + K * u t) t := fun t ht =>
    (((hasDerivAt_primitive_Ioo hg ht).const_add A).add
      ((hasDerivAt_primitive_Ioo hu ht).const_mul K)).congr_deriv (by ring)
  have hW_d : ∀ t ∈ Ioo a b, HasDerivAt W (Real.exp (-K * t) * (g t + K * (u t - H t))) t := fun t ht => by
    have he : HasDerivAt (fun s : ℝ => Real.exp (-K * s)) (-K * Real.exp (-K * t)) t :=
      ((Real.hasDerivAt_exp (-K * t)).comp t ((hasDerivAt_id t).const_mul (-K))).congr_deriv (by ring)
    exact (he.mul (hH_d t ht)).congr_deriv (by dsimp only [W, H]; ring)
  have hW_c : ContinuousOn W (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuousOn_const.add (continuousOn_primitive_Icc hab hg)).add
        (continuousOn_const.mul (continuousOn_primitive_Icc hab hu)))
  intro t ht
  have heg_c : ContinuousOn (fun r => Real.exp (-K * r) * g r) (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hg
  let Φ : ℝ → ℝ := fun s => W s - ∫ r in a..s, Real.exp (-K * r) * g r
  have hΦ_c : ContinuousOn Φ (Icc a t) :=
    (hW_c.mono (Icc_subset_Icc_right ht.2)).sub
      (continuousOn_primitive_Icc ht.1 (heg_c.mono (Icc_subset_Icc_right ht.2)))
  have hΦ_d : ∀ s ∈ Ioo a t, HasDerivAt Φ (Real.exp (-K * s) * (K * (u s - H s))) s := fun s hs => by
    have hI : s ∈ Ioo a b := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    exact ((hW_d s hI).sub (hasDerivAt_primitive_Ioo heg_c hI)).congr_deriv (by ring)
  have hΦ_anti : AntitoneOn Φ (Icc a t) := antitoneOn_of_deriv_nonpos (convex_Icc a t) hΦ_c
    (fun s hs => by rw [interior_Icc] at hs; exact (hΦ_d s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [interior_Icc] at hs; rw [(hΦ_d s hs).deriv]
      have hI : s ∈ Ioo a b := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr (hle s ⟨hI.1.le, hI.2.le⟩))))
  have hdiff : W t - W a ≤ ∫ s in a..t, Real.exp (-K * s) * g s := by
    have hle_a := hΦ_anti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
    dsimp only [Φ] at hle_a; simp only [intervalIntegral.integral_same, sub_zero] at hle_a
    linarith
  have hWa : W a = Real.exp (-K * a) * A := by simp [W, H]
  rw [hWa] at hdiff
  have hWt : H t ≤ Real.exp (K * t) * (Real.exp (-K * a) * A + ∫ s in a..t, Real.exp (-K * s) * g s) := by
    have := mul_le_mul_of_nonneg_left (show W t ≤ Real.exp (-K * a) * A + ∫ s in a..t, Real.exp (-K * s) * g s by linarith)
      (Real.exp_pos (K * t)).le
    have hl : Real.exp (K * t) * W t = H t := by
      dsimp only [W]; rw [← mul_assoc, ← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero, one_mul]
    rwa [hl] at this
  have hrew : Real.exp (K * t) * (Real.exp (-K * a) * A + ∫ s in a..t, Real.exp (-K * s) * g s) =
      Real.exp (K * (t - a)) * A + ∫ s in a..t, Real.exp (K * (t - s)) * g s := by
    have h1 : Real.exp (K * t) * (Real.exp (-K * a) * A) = Real.exp (K * (t - a)) * A := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have h2 : Real.exp (K * t) * ∫ s in a..t, Real.exp (-K * s) * g s =
        ∫ s in a..t, Real.exp (K * (t - s)) * g s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [mul_add, h1, h2]
  exact (hle t ht).trans (hWt.trans_eq hrew)

/-- Fubini-free 1D FTC bound for exponential convolutions:
for `f ≥ 0` continuous on `[0, T]` and `γ > 0`,
`γ * ∫ s in 0..t, ∫ r in 0..s, e^{-γ(s-r)} f(r) ≤ ∫ s in 0..t, f(s)`. -/
lemma integral_exp_conv_le {f : ℝ → ℝ} {γ T : ℝ} (hT : 0 ≤ T)
    (hf_c : ContinuousOn f (Icc 0 T)) (hf_nn : ∀ s ∈ Icc 0 T, 0 ≤ f s) :
    ∀ t ∈ Icc 0 T, γ * ∫ s in (0 : ℝ)..t, (∫ r in (0 : ℝ)..s, Real.exp (-γ * (s - r)) * f r) ≤
      ∫ s in (0 : ℝ)..t, f s := by
  let I : ℝ → ℝ := fun s => Real.exp (-γ * s) * ∫ r in (0 : ℝ)..s, Real.exp (γ * r) * f r
  have hI_eq : ∀ s : ℝ, I s = ∫ r in (0 : ℝ)..s, Real.exp (-γ * (s - r)) * f r := fun s => by
    dsimp only [I]; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [← mul_assoc, ← Real.exp_add, show -γ * s + γ * r = -γ * (s - r) by ring]
  have hef_c : ContinuousOn (fun r => Real.exp (γ * r) * f r) (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf_c
  have hI_c : ContinuousOn I (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_primitive_Icc hT hef_c)
  have hI_d : ∀ s ∈ Ioo 0 T, HasDerivAt I (f s - γ * I s) s := fun s hs => by
    have he : HasDerivAt (fun x : ℝ => Real.exp (-γ * x)) (-γ * Real.exp (-γ * s)) s :=
      ((Real.hasDerivAt_exp (-γ * s)).comp s ((hasDerivAt_id s).const_mul (-γ))).congr_deriv (by ring)
    refine (he.mul (hasDerivAt_primitive_Ioo hef_c hs)).congr_deriv ?_
    dsimp only [I]
    have h1 : Real.exp (-γ * s) * (Real.exp (γ * s) * f s) = f s := by
      rw [← mul_assoc, ← Real.exp_add, show -γ * s + γ * s = 0 by ring, Real.exp_zero, one_mul]
    linarith
  intro t ht
  have hftc : I t - I 0 = ∫ s in (0 : ℝ)..t, (f s - γ * I s) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hI_c.mono (Icc_subset_Icc_right ht.2))
      (fun s hs => hI_d s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
      (((hf_c.mono (Icc_subset_Icc_right ht.2)).sub
        (continuousOn_const.mul (hI_c.mono (Icc_subset_Icc_right ht.2)))).intervalIntegrable_of_Icc ht.1)).symm
  have hI0 : I 0 = 0 := by simp [I]
  have hIt_nn : 0 ≤ I t := mul_nonneg (Real.exp_pos _).le
    (intervalIntegral.integral_nonneg ht.1 fun r hr =>
      mul_nonneg (Real.exp_pos _).le (hf_nn r ⟨hr.1, hr.2.trans ht.2⟩))
  rw [intervalIntegral.integral_sub (f := f) (g := fun s => γ * I s)
    ((hf_c.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    ((continuousOn_const.mul (hI_c.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1),
    intervalIntegral.integral_const_mul, hI0, sub_zero] at hftc
  have hconv_eq : (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, Real.exp (-γ * (s - r)) * f r) =
      ∫ s in (0 : ℝ)..t, I s := intervalIntegral.integral_congr fun s _ => (hI_eq s).symm
  rw [hconv_eq]; linarith

end FoldExit.Incoming
