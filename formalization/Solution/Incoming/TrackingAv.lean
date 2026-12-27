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
public import Solution.Incoming.LinearLip
public import Solution.Incoming.CoupledPDE
public import Solution.Incoming.TrackingStrip
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Weak `X⁻¹` Speed Derivative `AvNeg1`, Reduced Height Expansion, and Eq. (4.18)

Rank-uniform (`n : ℕ`, including PDE `n = 0`):
- `norm_sub_le_of_left_deriv`: left-derivative MVT for `HasDerivWithinAt ... (Iic t) t`
- `exists_op_lip_ball`: uniform `‖Fu‖ ≤ μ₁ / 16` and Lipschitz bounds on `Fu`, `fv`, `Ua`, `Aa`
- `AvNeg1`, `AvNeg1_invQ_eq_fderiv_speed`, `norm_AvNeg1_le`, `AvNeg1_lip`
- `fderiv_height_eq_AvNeg1`, `nu_eq_mul_height_deriv`, `two_kappa_eq_mul_hgt_d2`
- `reduced_path_strong_and_height`: strong velocity `V_red θ`, `‖invQ (V_red θ - r.V)‖ ≤ C √r`,
  and `|height (r.path θ) - d_* * r| ≤ C * r^(3/2)` via `StrongMild.mild_lap_and_deriv_of_holder`
- `rootspeed_reduced` & `rootspeed_coupled` (eq. 4.18)
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff NNReal

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

/-! ### 1. Left-derivative mean value inequality -/

lemma norm_sub_le_of_left_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioc a b, HasDerivWithinAt f (f' t) (Iic t) t)
    (hbd : ∀ t ∈ Ioc a b, ‖f' t‖ ≤ M) :
    ‖f b - f a‖ ≤ M * (b - a) := by
  by_cases heq : a = b
  · subst heq; simp
  · have hab' : a < b := lt_of_le_of_ne hab heq
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set ε := δ / (b - a)
    have hε : 0 < ε := div_pos hδ (sub_pos.mpr hab')
    suffices h : ‖f b - f a‖ ≤ (M + ε) * (b - a) by
      rw [show (M + ε) * (b - a) = M * (b - a) + δ by
        dsimp only [ε]; field_simp [(sub_pos.mpr hab').ne']] at h
      exact h
    let S : Set ℝ := {t ∈ Icc a b | (M + ε) * (b - t) < ‖f b - f t‖}
    by_contra hnot; push Not at hnot
    have hSa : a ∈ S := ⟨left_mem_Icc.mpr hab, hnot⟩
    have hSbdd : BddAbove S := ⟨b, fun _ ht => ht.1.2⟩
    set s := sSup S
    have hs_I : s ∈ Icc a b := ⟨le_csSup hSbdd hSa, csSup_le ⟨a, hSa⟩ fun _ ht => ht.1.2⟩
    have hs_le : ‖f b - f s‖ ≤ (M + ε) * (b - s) := by
      by_cases hsb : s = b
      · rw [hsb]; simp
      · have hsb_lt : s < b := lt_of_le_of_ne hs_I.2 hsb
        have : (𝓝[Ioc s b] s).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hsb_lt]; infer_instance
        refine le_of_tendsto_of_tendsto
          ((continuousWithinAt_const.sub (hc s hs_I)).norm.mono_left
            (nhdsWithin_mono _ fun r (hr : r ∈ Ioc s b) => ⟨hs_I.1.trans hr.1.le, hr.2⟩))
          ((continuous_const.mul (continuous_const.sub continuous_id)).continuousWithinAt.mono_left
            (nhdsWithin_mono _ fun r (hr : r ∈ Ioc s b) => (show r ∈ Icc a b from ⟨hs_I.1.trans hr.1.le, hr.2⟩))) ?_
        rw [nhdsWithin_Ioc_eq_nhdsGT hsb_lt]
        filter_upwards [Ioo_mem_nhdsGT hsb_lt] with r hr
        by_contra hlt; push Not at hlt
        have hle := le_csSup hSbdd ⟨⟨hs_I.1.trans hr.1.le, hr.2.le⟩, hlt⟩
        linarith only [hle, hr.1]
    have hsa_lt : a < s := by
      by_contra hle; have heq' : s = a := le_antisymm (le_of_not_gt hle) hs_I.1
      rw [heq'] at hs_le; linarith only [hs_le, hnot]
    have hfd := hd s ⟨hsa_lt, hs_I.2⟩
    have hslope : Tendsto (fun u => ‖(s - u)⁻¹ • (f s - f u)‖) (𝓝[<] s) (𝓝 ‖f' s‖) := by
      have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp hfd).mono_left (by rw [Set.Iic_sdiff_right])
      refine (continuous_norm.continuousAt.tendsto.comp h1).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hsa_lt] with u hu
      simp only [Function.comp_def, slope_def_module,
        show (u - s)⁻¹ = -(s - u)⁻¹ by rw [← neg_sub s u, inv_neg], neg_smul, ← smul_neg, neg_sub]
    have hlt_bd : ‖f' s‖ < M + ε := lt_of_le_of_lt (hbd s ⟨hsa_lt, hs_I.2⟩) (by linarith only [hε])
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hslope.eventually (gt_mem_nhds hlt_bd)))
    have hub : sSup S ≤ s - η := csSup_le ⟨a, hSa⟩ fun u hu => by
      by_contra hgt; push Not at hgt
      have hle_s : u ≤ s := le_csSup hSbdd hu
      by_cases hus : u = s
      · rw [hus] at hu; linarith only [hs_le, hu.2]
      · have hlt_s : u < s := lt_of_le_of_ne hle_s hus
        have hd_u : dist u s < η := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt_s)]; linarith only [hgt]
        have hsu_b := hball hd_u hlt_s
        have hsu_p : 0 < s - u := sub_pos.mpr hlt_s
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsu_p)] at hsu_b
        have hdiff : ‖f s - f u‖ ≤ (M + ε) * (s - u) := by
          have := mul_lt_mul_of_pos_left hsu_b hsu_p
          rw [← mul_assoc, mul_inv_cancel₀ hsu_p.ne', one_mul] at this
          linarith only [this]
        have htri : ‖f b - f u‖ ≤ ‖f b - f s‖ + ‖f s - f u‖ := by
          have := norm_add_le (f b - f s) (f s - f u); simpa [sub_add_sub_cancel] using this
        linarith only [htri, hs_le, hdiff, hu.2]
    linarith only [hub, hη]

/-! ### 2. Rank-uniform operator Lipschitz bounds (`Fu`, `fv`, `Ua`, `Aa`) -/

private lemma proj_F_zero_eq (p : Model) (n : ℕ) (e : ℝ) (u v : X) :
    projCLM n (F p 0 e u v) = F p n e u v := by
  rw [projCLM_eq_proj]
  ext j; simp only [F, proj_apply]; by_cases h : n = 0 ∨ j < n <;> simp [h]

private lemma fderiv_F_u_comp_proj {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v : X}
    (hs : safe p e u v) :
    fderiv ℝ (fun u' => F p n e u' v) u =
      (projCLM n).comp (fderiv ℝ (fun u' => F p 0 e u' v) u) := by
  have hd : DifferentiableAt ℝ (fun u' => F p 0 e u' v) u :=
    ((contDiffAt_F hL 0 hs).differentiableAt (by simp)).comp
      (g := fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2)
      (f := fun u' : X => (e, u', v)) u
      ((differentiableAt_const e).prodMk (differentiableAt_id.prodMk (differentiableAt_const v)))
  have hc := (projCLM n).hasFDerivAt.comp u hd.hasFDerivAt
  have heq : (projCLM n ∘ fun u' => F p 0 e u' v) = fun u' => F p n e u' v :=
    funext fun u' => proj_F_zero_eq p n e u' v
  rw [heq] at hc
  exact hc.fderiv

private lemma norm_projCLM_le' (n : ℕ) : ‖projCLM n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [projCLM_eq_proj, one_mul]; exact norm_proj_le n x

private lemma d1_f_zero_eq_zero' {p : Model} (ha : admissible p) :
    fderiv ℝ p.f (0, 0, 0) (1, 0, 0) = 0 := by
  obtain ⟨_, _, C, _, hev⟩ := ha
  have hbd : ∀ᶠ t : ℝ in 𝓝 0, |p.H (t, 0, 0)| ≤ C * |t| ^ 3 := by
    have ht : Tendsto (fun t : ℝ => (t, (0 : ℝ), (0 : ℝ))) (𝓝 0) (𝓝 (0, 0, 0)) :=
      continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)
    exact (ht.eventually hev).mono fun t ht' => by simpa using ht'.2 le_rfl
  have h0 : p.H (0, 0, 0) = 0 := by simpa [abs_nonpos_iff] using hbd.self_of_nhds
  have hder0 : HasDerivAt (fun t : ℝ => p.H (t, 0, 0)) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht0 : Tendsto (fun t : ℝ => C * |t| ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => C * |t| ^ 2) 0 :=
        continuousAt_const.mul (continuous_abs.continuousAt.pow 2)
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      rwa [abs_zero, zero_pow (by norm_num), mul_zero] at this
    refine squeeze_zero_norm' ?_ ht0
    filter_upwards [nhdsWithin_le_nhds hbd, self_mem_nhdsWithin] with t ht (hne : t ≠ 0)
    rw [Real.norm_eq_abs, zero_add, h0, sub_zero, smul_eq_mul, abs_mul, abs_inv]
    calc |t|⁻¹ * |p.H (t, 0, 0)|
        ≤ |t|⁻¹ * (C * |t| ^ 3) := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (abs_nonneg t))
      _ = C * |t| ^ 2 := by have hta : |t| ≠ 0 := abs_ne_zero.mpr hne; field_simp [hta]
  have hf_d : HasFDerivAt p.f (fderiv ℝ p.f (0, 0, 0)) (0, 0, 0) :=
    ((contDiffAt_f_reaction hev.self_of_nhds.1.1).differentiableAt (by simp)).hasFDerivAt
  have hpair_d : HasDerivAt (fun t : ℝ => (t, (0 : ℝ), (0 : ℝ))) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  have hf_u : HasDerivAt (fun t : ℝ => p.f (t, 0, 0)) (fderiv ℝ p.f (0, 0, 0) (1, 0, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℝ), (0 : ℝ))) 0 hf_d hpair_d
  have hf_u' : HasDerivAt (fun t : ℝ => t ^ 2 - 0 + p.H (t, 0, 0)) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - (0 : ℝ)) 0 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).pow 2).sub_const (0 : ℝ)
      simpa using this
    exact (h1.fun_add hder0).congr_deriv (by ring)
  exact hf_u.unique hf_u'

/-- Rank-uniform small ball where `‖D_u F‖ ≤ μ₁ / 16` and `Fu`, `fv`, `Ua`, `Aa` are Lipschitz
(the last two at equilibrium points `speed = 0`). -/
theorem exists_op_lip_ball {p : Model} (ip : IncomingParams p) (ha : admissible p) :
    ∃ r_op > (0 : ℝ), r_op ≤ ip.R_inc ∧ ∃ L_op > (0 : ℝ),
      ∀ (n : ℕ) {a₁ a₂ : ℝ} {v₁ v₂ : X},
        let hL := ip.rp.fc.fb.hL
        let gp := ip.rp.fc.fb.gp
        let g := buildChart ip.rp.fc n
        |a₁| < r_op → |a₂| < r_op → ‖v₁‖ < r_op → ‖v₂‖ < r_op →
        ‖g.U a₁ v₁‖ < r_op → ‖g.U a₂ v₂‖ < r_op →
        let Fu₁ := fderiv ℝ (fun u' => F p n 0 u' v₁) (g.U a₁ v₁)
        let Fu₂ := fderiv ℝ (fun u' => F p n 0 u' v₂) (g.U a₂ v₂)
        let fv₁ := graphFv p hL gp n a₁ v₁
        let fv₂ := graphFv p hL gp n a₂ v₂
        let Ua₁ := deriv (fun b => g.U b v₁) a₁
        let Ua₂ := deriv (fun b => g.U b v₂) a₂
        let Aa₁ := deriv (fun b => speed p n g b v₁) a₁
        let Aa₂ := deriv (fun b => speed p n g b v₂) a₂
        ‖Fu₁‖ ≤ μ p 1 / 16 ∧
        ‖Fu₁ - Fu₂‖ ≤ L_op * (|a₁ - a₂| + ‖v₁ - v₂‖) ∧
        ‖fv₁ - fv₂‖ ≤ L_op * (|a₁ - a₂| + ‖v₁ - v₂‖) ∧
        (speed p n g a₁ v₁ = 0 → speed p n g a₂ v₂ = 0 →
          ‖Ua₁ - Ua₂‖ ≤ L_op * (|a₁ - a₂| + ‖v₁ - v₂‖) ∧
          |Aa₁ - Aa₂| ≤ L_op * (|a₁ - a₂| + ‖v₁ - v₂‖)) := by
  have hL : 0 < p.L := ha.1
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  let gp := ip.rp.fc.fb.gp
  have h0e : (0 : ℝ) ∈ Icc 0 ip.e_safe := ⟨le_rfl, ip.he_safe_pos.le⟩
  have h0n : ‖(0 : X)‖ < ip.R_inc := by simpa using ip.hR_inc_pos
  have hs0 : safe p 0 0 0 := ip.hsafe_ball 0 h0e 0 0 h0n h0n
  have hF_cd : ContDiffAt ℝ ∞ (fun q : ℝ × X × X => F p 0 q.1 q.2.1 q.2.2) (0, 0, 0) :=
    contDiffAt_F hL 0 hs0
  let DF : ℝ × X × X → (ℝ × X × X) →L[ℝ] X :=
    fun q => fderiv ℝ (fun q' : ℝ × X × X => F p 0 q'.1 q'.2.1 q'.2.2) q
  let embU : X →L[ℝ] (ℝ × X × X) := (0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] X))
  have hDu0 : (DF (0, 0, 0)).comp embU = 0 := by
    have hd := (hF_cd.differentiableAt (by simp)).hasFDerivAt
    have hin : HasFDerivAt (fun u' : X => ((0 : ℝ), u', (0 : X))) embU 0 :=
      (hasFDerivAt_const 0 0).prodMk ((hasFDerivAt_id 0).prodMk (hasFDerivAt_const 0 0))
    have hc := hd.comp (g := fun q' : ℝ × X × X => F p 0 q'.1 q'.2.1 q'.2.2)
      (f := fun u' : X => ((0 : ℝ), u', (0 : X))) 0 hin
    have hcomp_eq : ((fun q' : ℝ × X × X => F p 0 q'.1 q'.2.1 q'.2.2) ∘ fun u' : X => ((0 : ℝ), u', (0 : X))) =
        fun u' : X => F p 0 0 u' 0 := rfl
    rw [hcomp_eq] at hc
    rw [← hc.fderiv]
    ext y j
    rw [fderiv_F_u hL 0 hs0]
    simp only [proj_zero, zero_apply, lp.coeFn_zero]
    have hfn : (fun x => fderiv ℝ p.f (value p 0 x, value p 0 x, 0) (1, 0, 0) * value p y x) =
        fun _ => (0 : ℝ) := funext fun x => by simp [value_zero, d1_f_zero_eq_zero' ha]
    change (bundle (analysis p fun x => fderiv ℝ p.f (value p 0 x, value p 0 x, 0) (1, 0, 0) * value p y x)) j = 0
    rw [hfn]
    have ha0 : analysis p (fun _ => (0 : ℝ)) = fun _ => 0 := funext fun _ => by simp [analysis]
    rw [ha0]
    have hmem0 : Memℓp (fun _ : ℕ => (0 : ℝ)) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]; simp
    rw [bundle_apply_of_mem hmem0 j]
  have hDF_cd : ContDiffAt ℝ 2 DF (0, 0, 0) :=
    hF_cd.fderiv_right (by simp : (2 : WithTop ℕ∞) + 1 ≤ ∞)
  have hnorm_ev1 : ∀ᶠ q : ℝ × X × X in 𝓝 (0, 0, 0), ‖(DF q).comp embU‖ ≤ μ p 1 / 16 := by
    have hc : ContinuousAt (fun q => ‖(DF q).comp embU‖) (0, 0, 0) :=
      (((ContinuousLinearMap.compL ℝ X (ℝ × X × X) X).flip embU).continuous.continuousAt.comp
        hDF_cd.continuousAt).norm
    exact (hc.eventually (gt_mem_nhds (by simp [hDu0]; positivity : ‖(DF (0, 0, 0)).comp embU‖ < μ p 1 / 16))).mono
      fun _ h => h.le
  have hD2_ev : ∀ᶠ q : ℝ × X × X in 𝓝 (0, 0, 0),
      DifferentiableAt ℝ DF q ∧ ‖fderiv ℝ DF q‖ ≤ ‖fderiv ℝ DF (0, 0, 0)‖ + 1 :=
    (hDF_cd.eventually (by simp)).mono (fun _ hq => hq.differentiableAt (by norm_num)) |>.and
      (((hDF_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt.norm).eventually
        (gt_mem_nhds (by linarith)) |>.mono fun _ h => h.le)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.mp (hnorm_ev1.and hD2_ev)
  let r_op := min ip.R_inc (min r₁ (min gp.A_g gp.V_g))
  have hr_op : 0 < r_op := lt_min ip.hR_inc_pos (lt_min hr₁ (lt_min gp.hA_pos gp.hV_pos))
  let L_DF := ‖fderiv ℝ DF (0, 0, 0)‖ + 1
  have hL_DF : 0 < L_DF := by positivity
  let L_U := 5 / 4 + gp.C_v
  let L_F := L_DF * (L_U + 1)
  have hL_F : 0 < L_F := by have := gp.hC_v_pos; positivity
  let L_Ua := (45 / 8 : ℝ) * (μ p 1)⁻¹ * L_F
  let L_Aa := ((45 / 128 : ℝ) + 5 / 4) * L_F
  let L_op := max L_F (max L_Ua L_Aa)
  refine ⟨r_op, hr_op, min_le_left _ _, L_op, by positivity, ?_⟩
  intro n a₁ a₂ v₁ v₂ _ _ _ ha₁ ha₂ hv₁ hv₂ hu₁ hu₂
  dsimp only
  have hr_inc : r_op ≤ ip.R_inc := min_le_left _ _
  have hr_r1 : r_op ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_A : r_op ≤ gp.A_g := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_V : r_op ≤ gp.V_g := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs₁ := ip.hsafe_ball 0 h0e _ _ (lt_of_lt_of_le hu₁ hr_inc) (lt_of_lt_of_le hv₁ hr_inc)
  have hs₂ := ip.hsafe_ball 0 h0e _ _ (lt_of_lt_of_le hu₂ hr_inc) (lt_of_lt_of_le hv₂ hr_inc)
  have hmem_ball : ∀ u v : X, ‖u‖ < r_op → ‖v‖ < r_op → dist ((0 : ℝ), u, v) (0, 0, 0) < r₁ :=
    fun u v hu hv => by
      simp only [Prod.dist_eq, dist_self, dist_zero_right]
      exact max_lt hr₁ (max_lt (lt_of_lt_of_le hu hr_r1) (lt_of_lt_of_le hv hr_r1))
  have hFu_eq : ∀ u v, safe p 0 u v → fderiv ℝ (fun u' => F p n 0 u' v) u = (projCLM n).comp ((DF (0, u, v)).comp embU) :=
    fun u v hs => by
      rw [fderiv_F_u_comp_proj hL n hs]; congr 1
      have hd := ((contDiffAt_F hL 0 hs).differentiableAt (by simp)).hasFDerivAt
      have hin : HasFDerivAt (fun u' : X => ((0 : ℝ), u', v)) embU u :=
        (hasFDerivAt_const 0 u).prodMk ((hasFDerivAt_id u).prodMk (hasFDerivAt_const v u))
      have hc := hd.comp (g := fun q' : ℝ × X × X => F p 0 q'.1 q'.2.1 q'.2.2)
        (f := fun u' : X => ((0 : ℝ), u', v)) u hin
      have hce : ((fun q' : ℝ × X × X => F p 0 q'.1 q'.2.1 q'.2.2) ∘ fun u' : X => ((0 : ℝ), u', v)) =
          fun u' : X => F p 0 0 u' v := rfl
      rw [hce] at hc; exact hc.fderiv
  have hFu_bd : ∀ a v, ‖(buildChart ip.rp.fc n).U a v‖ < r_op → ‖v‖ < r_op →
      ‖fderiv ℝ (fun u' => F p n 0 u' v) ((buildChart ip.rp.fc n).U a v)‖ ≤ μ p 1 / 16 := by
    intro a v hu hv
    have hs := ip.hsafe_ball 0 h0e _ _ (lt_of_lt_of_le hu hr_inc) (lt_of_lt_of_le hv hr_inc)
    rw [hFu_eq _ _ hs]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_projCLM_le' n) (norm_nonneg _)).trans
        (by rw [one_mul]; exact (hball (hmem_ball _ _ hu hv)).1))
  have hFu1_bd := hFu_bd a₁ v₁ hu₁ hv₁
  have hDF_lip : ‖DF (0, (buildChart ip.rp.fc n).U a₁ v₁, v₁) -
      DF (0, (buildChart ip.rp.fc n).U a₂ v₂, v₂)‖ ≤
      L_DF * max ‖(buildChart ip.rp.fc n).U a₁ v₁ - (buildChart ip.rp.fc n).U a₂ v₂‖ ‖v₁ - v₂‖ := by
    have hcvx : Convex ℝ (Metric.ball ((0 : ℝ), (0 : X), (0 : X)) r₁) := convex_ball _ _
    have hm := hcvx.norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => (hball (Metric.mem_ball.mp hq)).2.1)
      (fun q hq => (hball (Metric.mem_ball.mp hq)).2.2)
      (Metric.mem_ball.mpr (hmem_ball _ _ hu₂ hv₂))
      (Metric.mem_ball.mpr (hmem_ball _ _ hu₁ hv₁))
    refine hm.trans_eq ?_
    congr 1
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
    rw [max_eq_right (le_max_of_le_left (norm_nonneg _))]
  have hv₁R : ‖v₁‖ < gp.R_g := lt_of_lt_of_le (lt_of_lt_of_le hv₁ hr_V) gp.hV_le_R
  have hv₂R : ‖v₂‖ < gp.R_g := lt_of_lt_of_le (lt_of_lt_of_le hv₂ hr_V) gp.hV_le_R
  have hU_diff : ‖(buildChart ip.rp.fc n).U a₁ v₁ - (buildChart ip.rp.fc n).U a₂ v₂‖ ≤
      L_U * (|a₁ - a₂| + ‖v₁ - v₂‖) := by
    have h1 := norm_sub_le_of_left_deriv (f := fun b => graphU p hL gp n b v₁)
      (f' := fun b => deriv (fun b' => graphU p hL gp n b' v₁) b)
      (a := min a₁ a₂) (b := max a₁ a₂) (M := 5 / 4) min_le_max (by norm_num)
      (fun b _ => (ContinuousAt.comp (g := fun q : ℝ × X => graphU p hL gp n q.1 q.2)
        (f := fun s : ℝ => (s, v₁))
        (contDiffAt_graphU_five hL gp n b hv₁R).continuousAt
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt)
      (fun b _ => ((ContDiffAt.comp (g := fun q : ℝ × X => graphU p hL gp n q.1 q.2)
        (f := fun s : ℝ => (s, v₁)) b
        (contDiffAt_graphU_five hL gp n b hv₁R)
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt)
      (fun b _ => norm_deriv_graphU_a_le' hL gp n b hv₁R)
    have hUa_d : ‖graphU p hL gp n a₁ v₁ - graphU p hL gp n a₂ v₁‖ ≤ (5 / 4 : ℝ) * |a₁ - a₂| := by
      rcases le_total a₁ a₂ with hle | hle
      · rw [min_eq_left hle, max_eq_right hle, norm_sub_rev] at h1
        rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      · rw [min_eq_right hle, max_eq_left hle] at h1
        rwa [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hUv_d : ‖graphU p hL gp n a₂ v₁ - graphU p hL gp n a₂ v₂‖ ≤ gp.C_v * ‖v₁ - v₂‖ := by
      change ‖(flat a₂ + graphFluct p hL gp n a₂ v₁) - (flat a₂ + graphFluct p hL gp n a₂ v₂)‖ ≤ _
      rw [add_sub_add_left_eq_sub]
      exact graphFluct_lipschitz_v hL gp n a₂ hv₁R hv₂R
    have htri := norm_add_le (graphU p hL gp n a₁ v₁ - graphU p hL gp n a₂ v₁)
      (graphU p hL gp n a₂ v₁ - graphU p hL gp n a₂ v₂)
    rw [sub_add_sub_cancel] at htri
    change ‖graphU p hL gp n a₁ v₁ - graphU p hL gp n a₂ v₂‖ ≤ _
    dsimp only [L_U]
    linarith only [htri, hUa_d, hUv_d, mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) (norm_nonneg (v₁ - v₂)),
      mul_nonneg gp.hC_v_pos.le (abs_nonneg (a₁ - a₂))]
  have hDF_d : ‖DF (0, (buildChart ip.rp.fc n).U a₁ v₁, v₁) -
      DF (0, (buildChart ip.rp.fc n).U a₂ v₂, v₂)‖ ≤ L_F * (|a₁ - a₂| + ‖v₁ - v₂‖) := by
    have hmax : max ‖(buildChart ip.rp.fc n).U a₁ v₁ - (buildChart ip.rp.fc n).U a₂ v₂‖ ‖v₁ - v₂‖ ≤
        (L_U + 1) * (|a₁ - a₂| + ‖v₁ - v₂‖) :=
      max_le (hU_diff.trans (by nlinarith only [abs_nonneg (a₁ - a₂), norm_nonneg (v₁ - v₂)]))
        (by have := gp.hC_v_pos; dsimp only [L_U]; nlinarith only [this, abs_nonneg (a₁ - a₂), norm_nonneg (v₁ - v₂)])
    exact hDF_lip.trans ((mul_le_mul_of_nonneg_left hmax hL_DF.le).trans_eq (by dsimp only [L_F]; ring))
  have hFu_diff : ‖fderiv ℝ (fun u' => F p n 0 u' v₁) ((buildChart ip.rp.fc n).U a₁ v₁) -
      fderiv ℝ (fun u' => F p n 0 u' v₂) ((buildChart ip.rp.fc n).U a₂ v₂)‖ ≤
      L_F * (|a₁ - a₂| + ‖v₁ - v₂‖) := by
    rw [hFu_eq _ _ hs₁, hFu_eq _ _ hs₂]
    have heq : (projCLM n).comp ((DF (0, (buildChart ip.rp.fc n).U a₁ v₁, v₁)).comp embU) -
        (projCLM n).comp ((DF (0, (buildChart ip.rp.fc n).U a₂ v₂, v₂)).comp embU) =
        (projCLM n).comp ((DF (0, (buildChart ip.rp.fc n).U a₁ v₁, v₁) -
          DF (0, (buildChart ip.rp.fc n).U a₂ v₂, v₂)).comp embU) := by
      refine ContinuousLinearMap.ext fun y => ?_; simp [ContinuousLinearMap.comp_apply, sub_apply]
    have hemb : ‖embU‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      simp [embU, Prod.norm_def]
    rw [heq]
    calc _ ≤ ‖projCLM n‖ * (‖DF _ - DF _‖ * ‖embU‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖DF _ - DF _‖ * 1) := by gcongr; exact norm_projCLM_le' n
      _ = ‖DF _ - DF _‖ := by ring
      _ ≤ L_F * (|a₁ - a₂| + ‖v₁ - v₂‖) := hDF_d
  have hfv_diff : ‖graphFv p hL gp n a₁ v₁ - graphFv p hL gp n a₂ v₂‖ ≤
      L_F * (|a₁ - a₂| + ‖v₁ - v₂‖) := by
    rw [graphFv_eq_fderiv_F hL gp n hs₁, graphFv_eq_fderiv_F hL gp n hs₂]
    change ‖(DF (0, graphU p hL gp n a₁ v₁, v₁) - DF (0, graphU p hL gp n a₂ v₂, v₂)) (0, 0, flat 1)‖ ≤ _
    refine ((DF _ - DF _).le_opNorm _).trans ?_
    have hn : ‖((0 : ℝ), (0 : X), flat 1)‖ = 1 := by
      simp [Prod.norm_def, FoldExit.Spectral.norm_flat]
    rw [hn, mul_one]; exact hDF_d
  refine ⟨hFu1_bd,
    hFu_diff.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hfv_diff.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    fun hsp₁ hsp₂ => ?_⟩
  set Fu₁ := fderiv ℝ (fun u' => F p n 0 u' v₁) ((buildChart ip.rp.fc n).U a₁ v₁)
  set Fu₂ := fderiv ℝ (fun u' => F p n 0 u' v₂) ((buildChart ip.rp.fc n).U a₂ v₂)
  set Ua₁ := deriv (fun b => (buildChart ip.rp.fc n).U b v₁) a₁
  set Ua₂ := deriv (fun b => (buildChart ip.rp.fc n).U b v₂) a₂
  set Aa₁ := deriv (fun b => speed p n (buildChart ip.rp.fc n) b v₁) a₁
  set Aa₂ := deriv (fun b => speed p n (buildChart ip.rp.fc n) b v₂) a₂
  have h1 := lap_deriv_graphU_a hL gp n (buildChart ip.rp.fc n) rfl (lt_of_lt_of_le ha₁ hr_A) (lt_of_lt_of_le hv₁ hr_V) hsp₁
  have h2 := lap_deriv_graphU_a hL gp n (buildChart ip.rp.fc n) rfl (lt_of_lt_of_le ha₂ hr_A) (lt_of_lt_of_le hv₂ hr_V) hsp₂
  have hUa₁_avg : avg Ua₁ = 1 := avg_deriv_graphU_a hL gp n a₁ hv₁R
  have hUa₂_avg : avg Ua₂ = 1 := avg_deriv_graphU_a hL gp n a₂ hv₂R
  have hUa₁_bd : ‖Ua₁‖ ≤ 5 / 4 := norm_deriv_graphU_a_le' hL gp n a₁ hv₁R
  have hUa₂_bd : ‖Ua₂‖ ≤ 5 / 4 := norm_deriv_graphU_a_le' hL gp n a₂ hv₂R
  have hAa₁_eq : Aa₁ = avg (Fu₁ Ua₁) := by
    have h0 := h1 0; rw [mu_zero, neg_zero, zero_mul] at h0
    change Aa₁ * Ua₁ 0 - Fu₁ Ua₁ 0 = 0 at h0
    have hUa10 : Ua₁ 0 = 1 := hUa₁_avg
    rw [hUa10, mul_one] at h0; exact sub_eq_zero.mp h0
  have hAa₂_eq : Aa₂ = avg (Fu₂ Ua₂) := by
    have h0 := h2 0; rw [mu_zero, neg_zero, zero_mul] at h0
    change Aa₂ * Ua₂ 0 - Fu₂ Ua₂ 0 = 0 at h0
    have hUa20 : Ua₂ 0 = 1 := hUa₂_avg
    rw [hUa20, mul_one] at h0; exact sub_eq_zero.mp h0
  have hAa₁_bd : |Aa₁| ≤ (5 / 4 : ℝ) * (μ p 1 / 16) := by
    rw [hAa₁_eq]
    calc |avg (Fu₁ Ua₁)| ≤ ‖Fu₁ Ua₁‖ := lp.norm_apply_le_norm (by simp) _ 0
      _ ≤ ‖Fu₁‖ * ‖Ua₁‖ := Fu₁.le_opNorm Ua₁
      _ ≤ (μ p 1 / 16) * (5 / 4) := mul_le_mul hFu1_bd hUa₁_bd (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hAa_sub : |Aa₁ - Aa₂| ≤ (μ p 1 / 16) * ‖Ua₁ - Ua₂‖ + (5 / 4 : ℝ) * ‖Fu₁ - Fu₂‖ := by
    rw [hAa₁_eq, hAa₂_eq]
    have hrew : avg (Fu₁ Ua₁) - avg (Fu₂ Ua₂) = avg (Fu₁ (Ua₁ - Ua₂)) + avg ((Fu₁ - Fu₂) Ua₂) := by
      change avgCLM (Fu₁ Ua₁) - avgCLM (Fu₂ Ua₂) = avgCLM (Fu₁ (Ua₁ - Ua₂)) + avgCLM ((Fu₁ - Fu₂) Ua₂)
      rw [← map_sub, ← map_add, map_sub]; simp [sub_apply]
    rw [hrew]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (lp.norm_apply_le_norm (by simp) _ 0).trans
        ((Fu₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right hFu1_bd (norm_nonneg _)))
    · exact (lp.norm_apply_le_norm (by simp) _ 0).trans
        (((Fu₁ - Fu₂).le_opNorm _).trans ((mul_le_mul_of_nonneg_left hUa₂_bd (norm_nonneg _)).trans_eq (by ring)))
  have havg_d : avg (Ua₁ - Ua₂) = 0 := by
    change avgCLM (Ua₁ - Ua₂) = 0; rw [map_sub]; change avg Ua₁ - avg Ua₂ = 0; rw [hUa₁_avg, hUa₂_avg, sub_self]
  have hlap_d : lap p (Ua₁ - Ua₂) ((Aa₁ • Ua₁ - Fu₁ Ua₁) - (Aa₂ • Ua₂ - Fu₂ Ua₂)) := fun j => by
    have e1 := h1 j; have e2 := h2 j
    change (Aa₁ • Ua₁ - Fu₁ Ua₁ - (Aa₂ • Ua₂ - Fu₂ Ua₂)) j = -μ p j * (Ua₁ - Ua₂) j
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
    linarith only [e1, e2]
  have hd_eq : Ua₁ - Ua₂ = negLapInv p hL ((Aa₁ • Ua₁ - Fu₁ Ua₁) - (Aa₂ • Ua₂ - Fu₂ Ua₂)) :=
    eq_negLapInv_of_lap hL havg_d hlap_d
  have hrhs_bd : ‖(Aa₁ • Ua₁ - Fu₁ Ua₁) - (Aa₂ • Ua₂ - Fu₂ Ua₂)‖ ≤
      (5 / 4 : ℝ) * |Aa₁ - Aa₂| + |Aa₁| * ‖Ua₁ - Ua₂‖ +
      (μ p 1 / 16) * ‖Ua₁ - Ua₂‖ + (5 / 4 : ℝ) * ‖Fu₁ - Fu₂‖ := by
    have hrew : (Aa₁ • Ua₁ - Fu₁ Ua₁) - (Aa₂ • Ua₂ - Fu₂ Ua₂) =
        (Aa₁ - Aa₂) • Ua₂ + Aa₁ • (Ua₁ - Ua₂) - Fu₁ (Ua₁ - Ua₂) - (Fu₁ - Fu₂) Ua₂ := by
      rw [sub_smul, smul_sub, map_sub, sub_apply]; abel
    rw [hrew]
    have t1 : ‖(Aa₁ - Aa₂) • Ua₂‖ ≤ (5 / 4 : ℝ) * |Aa₁ - Aa₂| := by
      rw [norm_smul, Real.norm_eq_abs]; nlinarith only [hUa₂_bd, abs_nonneg (Aa₁ - Aa₂)]
    have t2 : ‖Aa₁ • (Ua₁ - Ua₂)‖ = |Aa₁| * ‖Ua₁ - Ua₂‖ := by rw [norm_smul, Real.norm_eq_abs]
    have t3 : ‖Fu₁ (Ua₁ - Ua₂)‖ ≤ (μ p 1 / 16) * ‖Ua₁ - Ua₂‖ :=
      (Fu₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right hFu1_bd (norm_nonneg _))
    have t4 : ‖(Fu₁ - Fu₂) Ua₂‖ ≤ (5 / 4 : ℝ) * ‖Fu₁ - Fu₂‖ :=
      ((Fu₁ - Fu₂).le_opNorm _).trans ((mul_le_mul_of_nonneg_left hUa₂_bd (norm_nonneg _)).trans_eq (by ring))
    have htri := (norm_sub_le ((Aa₁ - Aa₂) • Ua₂ + Aa₁ • (Ua₁ - Ua₂) - Fu₁ (Ua₁ - Ua₂)) ((Fu₁ - Fu₂) Ua₂)).trans
      (add_le_add ((norm_sub_le ((Aa₁ - Aa₂) • Ua₂ + Aa₁ • (Ua₁ - Ua₂)) (Fu₁ (Ua₁ - Ua₂))).trans
        (add_le_add (norm_add_le ((Aa₁ - Aa₂) • Ua₂) (Aa₁ • (Ua₁ - Ua₂))) le_rfl)) le_rfl)
    linarith only [htri, t1, t2, t3, t4]
  have hUa_sub : ‖Ua₁ - Ua₂‖ ≤ L_Ua * (|a₁ - a₂| + ‖v₁ - v₂‖) := by
    have h1n : ‖Ua₁ - Ua₂‖ ≤ (μ p 1)⁻¹ * ((5 / 4 : ℝ) * |Aa₁ - Aa₂| + |Aa₁| * ‖Ua₁ - Ua₂‖ +
        (μ p 1 / 16) * ‖Ua₁ - Ua₂‖ + (5 / 4 : ℝ) * ‖Fu₁ - Fu₂‖) := by
      conv_lhs => rw [hd_eq]
      exact ((negLapInv p hL).le_opNorm _).trans
        (mul_le_mul (norm_negLapInv_le hL) hrhs_bd (norm_nonneg _) (by positivity))
    have hmul_a : (μ p 1)⁻¹ * ((5 / 4 : ℝ) * (μ p 1 / 16) * ‖Ua₁ - Ua₂‖ +
        (5 / 4 : ℝ) * (μ p 1 / 16) * ‖Ua₁ - Ua₂‖ + (μ p 1 / 16) * ‖Ua₁ - Ua₂‖) =
        (7 / 32 : ℝ) * ‖Ua₁ - Ua₂‖ := by field_simp [hμ1.ne']; ring
    have hcoef := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hAa_sub (by norm_num : (0 : ℝ) ≤ 5 / 4))
      (mul_le_mul_of_nonneg_right hAa₁_bd (norm_nonneg (Ua₁ - Ua₂))))
      (le_refl ((μ p 1 / 16) * ‖Ua₁ - Ua₂‖ + (5 / 4 : ℝ) * ‖Fu₁ - Fu₂‖))
    have hstep := h1n.trans (mul_le_mul_of_nonneg_left
      (by linarith only [hcoef] :
        (5 / 4 : ℝ) * |Aa₁ - Aa₂| + |Aa₁| * ‖Ua₁ - Ua₂‖ + (μ p 1 / 16) * ‖Ua₁ - Ua₂‖ + (5 / 4 : ℝ) * ‖Fu₁ - Fu₂‖ ≤
        ((5 / 4 : ℝ) * (μ p 1 / 16) * ‖Ua₁ - Ua₂‖ + (5 / 4 : ℝ) * (μ p 1 / 16) * ‖Ua₁ - Ua₂‖ +
          (μ p 1 / 16) * ‖Ua₁ - Ua₂‖) + (25 / 16 + 5 / 4 : ℝ) * ‖Fu₁ - Fu₂‖) (by positivity))
    rw [mul_add, hmul_a] at hstep
    have hhalf : ‖Ua₁ - Ua₂‖ ≤ (45 / 8 : ℝ) * (μ p 1)⁻¹ * ‖Fu₁ - Fu₂‖ := by
      linarith only [hstep, mul_nonneg (inv_nonneg.mpr hμ1.le) (norm_nonneg (Fu₁ - Fu₂))]
    exact hhalf.trans ((mul_le_mul_of_nonneg_left hFu_diff (by positivity : 0 ≤ (45 / 8 : ℝ) * (μ p 1)⁻¹)).trans_eq
      (by dsimp only [L_Ua]; ring))
  have hAa_fin : |Aa₁ - Aa₂| ≤ L_Aa * (|a₁ - a₂| + ‖v₁ - v₂‖) := by
    have h1 := hAa_sub.trans (add_le_add (mul_le_mul_of_nonneg_left hUa_sub (by positivity))
      (mul_le_mul_of_nonneg_left hFu_diff (by norm_num)))
    have hsimp : (μ p 1 / 16) * (L_Ua * (|a₁ - a₂| + ‖v₁ - v₂‖)) + (5 / 4 : ℝ) * (L_F * (|a₁ - a₂| + ‖v₁ - v₂‖)) =
        L_Aa * (|a₁ - a₂| + ‖v₁ - v₂‖) := by
      dsimp only [L_Ua, L_Aa]; field_simp [hμ1.ne']; ring
    rw [hsimp] at h1; exact h1
  exact ⟨hUa_sub.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)),
    hAa_fin.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))⟩

/-! ### 3. Weak `X⁻¹` speed derivative `AvNeg1` -/

/-- Weak `X⁻¹ → ℝ` derivative `A_v(a, v)` on `P_n X` (matches `fderiv ℝ (speed p n g a) v`
at every equilibrium point `speed p n g a v = 0`). -/
def AvNeg1 {p : Model} (fc : FoldChartParams p) (n : ℕ) (a : ℝ) (v : X) : X →L[ℝ] ℝ :=
  let hL := fc.fb.hL
  let gp := fc.fb.gp
  let g := buildChart fc n
  let Mfv := mulXNeg1CLM p hL n (graphFv p hL gp n a v)
  let zCLM : X →L[ℝ] X := (solveStableNeg1CLM hL gp n a v).comp Mfv
  let FuCLM : X →L[ℝ] X := fderiv ℝ (fun u' => F p n 0 u' v) (g.U a v)
  avgCLM.comp (FuCLM.comp zCLM) + (innerSL ℝ (flat 1)).comp Mfv

lemma duNeg1_eq_AvNeg1 {p : Model} (fc : FoldChartParams p) (n : ℕ) (v : X) :
    let g := buildChart fc n
    let a := g.low v
    let Ua := deriv (fun b => g.U b v) a
    let Aa := deriv (fun b => speed p n g b v) a
    let Mfv := mulXNeg1CLM p fc.fb.hL n (graphFv p fc.fb.hL fc.fb.gp n a v)
    let zCLM : X →L[ℝ] X := (solveStableNeg1CLM fc.fb.hL fc.fb.gp n a v).comp Mfv
    duNeg1 fc n v = ((-Aa⁻¹) • AvNeg1 fc n a v).smulRight Ua + zCLM := rfl

lemma AvNeg1_invQ_eq_fderiv_speed {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {a : ℝ} {v h : X} (ha : |a| < fc.fb.gp.A_g) (hv : ‖v‖ < fc.fb.gp.V_g)
    (hsp : speed p n (buildChart fc n) a v = 0) (hh : proj n h = h) :
    AvNeg1 fc n a v (invQCLM p h) = fderiv ℝ (speed p n (buildChart fc n) a) v h := by
  let hL := fc.fb.hL
  let gp := fc.fb.gp
  let g := buildChart fc n
  let u := g.U a v
  let Ua := deriv (fun b => g.U b v) a
  let Fu := fderiv ℝ (fun u' => F p n 0 u' v) u
  let Fv := fderiv ℝ (fun v' => F p n 0 u v') v
  have hvR : ‖v‖ < gp.R_g := lt_of_lt_of_le hv gp.hV_le_R
  have hs_u : safe p 0 u v := safe_graphU hL gp n ha hv
  have hU_d : DifferentiableAt ℝ (fun v' => g.U a v') v :=
    ((contDiffAt_graphU_five hL gp n a hvR).comp v
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  set Uv := fderiv ℝ (fun v' => g.U a v') v h
  have hUv_avg : avg Uv = 0 := by
    have hev : (avgCLM ∘ fun v' => g.U a v') =ᶠ[𝓝 v] fun _ => a := by
      filter_upwards [(continuous_norm.continuousAt (x := v)).eventually (gt_mem_nhds hvR)] with v' hv'
      exact avg_graphU hL gp n a hv'
    have h0 := (avgCLM.hasFDerivAt.comp v hU_d.hasFDerivAt).congr_of_eventuallyEq hev.symm
    exact congrArg (fun L : X →L[ℝ] ℝ => L h) (h0.unique (hasFDerivAt_const a v))
  have hF_d : DifferentiableAt ℝ (fun q : X × X => F p n 0 q.1 q.2) (u, v) :=
    ((contDiffAt_F hL n hs_u).comp (u, v)
      ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)).differentiableAt (by simp)
  have hline_hd : HasDerivAt (fun t : ℝ => v + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add v
  have hU_t : HasDerivAt (fun t : ℝ => g.U a (v + t • h)) Uv 0 := by
    have h1 : HasFDerivAt (fun v' => g.U a v') (fderiv ℝ (fun v' => g.U a v') v) (v + (0 : ℝ) • h) := by
      rw [zero_smul, add_zero]; exact hU_d.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => v + t • h) 0 h1 hline_hd
  have hF_t : HasDerivAt (fun t : ℝ => F p n 0 (g.U a (v + t • h)) (v + t • h)) (Fu Uv + Fv h) 0 := by
    have hF_hd' : HasFDerivAt (fun q : X × X => F p n 0 q.1 q.2)
        (fderiv ℝ (fun q : X × X => F p n 0 q.1 q.2) (u, v))
        (g.U a (v + (0 : ℝ) • h), v + (0 : ℝ) • h) := by
      rw [zero_smul, add_zero]; exact hF_d.hasFDerivAt
    have hc := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (g.U a (v + t • h), v + t • h))
      0 hF_hd' (hU_t.prodMk hline_hd)
    have hsp_f : fderiv ℝ (fun q : X × X => F p n 0 q.1 q.2) (u, v) (Uv, h) = Fu Uv + Fv h := by
      have hsplit : (Uv, h) = (Uv, (0 : X)) + ((0 : X), h) := by ext <;> simp
      rw [hsplit, map_add]
      have hinl : HasFDerivAt (fun u' : X => (u', v)) (ContinuousLinearMap.inl ℝ X X) u :=
        (hasFDerivAt_id u).prodMk (hasFDerivAt_const v u)
      have hinr : HasFDerivAt (fun v' : X => (u, v')) (ContinuousLinearMap.inr ℝ X X) v :=
        (hasFDerivAt_const u v).prodMk (hasFDerivAt_id v)
      have h1 := (hF_d.hasFDerivAt.comp (g := fun q : X × X => F p n 0 q.1 q.2) (f := fun u' : X => (u', v)) u hinl).fderiv
      have h2 := (hF_d.hasFDerivAt.comp (g := fun q : X × X => F p n 0 q.1 q.2) (f := fun v' : X => (u, v')) v hinr).fderiv
      have he1 : fderiv ℝ (fun q : X × X => F p n 0 q.1 q.2) (u, v) (Uv, 0) = Fu Uv :=
        (congrArg (fun T : X →L[ℝ] X => T Uv) h1).symm
      have he2 : fderiv ℝ (fun q : X × X => F p n 0 q.1 q.2) (u, v) (0, h) = Fv h :=
        (congrArg (fun T : X →L[ℝ] X => T h) h2).symm
      rw [he1, he2]
    exact hc.congr_deriv hsp_f
  have hsp_d : HasDerivAt (fun t : ℝ => speed p n g a (v + t • h)) (avg (Fu Uv + Fv h)) 0 :=
    avgCLM.hasFDerivAt.comp_hasDerivAt 0 hF_t
  have hsp_eq : avg (Fu Uv + Fv h) = fderiv ℝ (speed p n g a) v h := by
    have hsd_hd := avgCLM.hasFDerivAt.comp v
      (hF_d.hasFDerivAt.comp (g := fun q : X × X => F p n 0 q.1 q.2)
        (f := fun v' : X => (g.U a v', v')) v (hU_d.hasFDerivAt.prodMk (hasFDerivAt_id v)))
    have hce : (avgCLM ∘ (fun q : X × X => F p n 0 q.1 q.2) ∘ fun v' : X => (g.U a v', v')) =
        speed p n g a := rfl
    rw [hce] at hsd_hd
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => v + t • h) 0
      (by rw [zero_smul, add_zero]; exact hsd_hd) hline_hd
    rw [← hsd_hd.fderiv] at h1
    exact hsp_d.unique h1
  -- Differentiate `speed(a, v') * U_a(a, v')_j` at `t = 0`: since `speed(a, v) = 0`, product rule gives `(avg (Fu Uv + Fv h)) * Ua j`!
  have hUa_hd : HasDerivAt (fun t : ℝ => deriv (fun b => g.U b (v + t • h)) a)
      (fderiv ℝ (fun q : ℝ × X => fderiv ℝ (fun z : ℝ × X => g.U z.1 z.2) q (1, 0)) (a, v) (0, h)) 0 := by
    have hcd : ContDiffAt ℝ 1 (fun q : ℝ × X => fderiv ℝ (fun z : ℝ × X => g.U z.1 z.2) q (1, 0)) (a, v) :=
      ((contDiffAt_graphU_five hL gp n a hvR).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 5)).clm_apply (contDiffAt_const (c := ((1 : ℝ), (0 : X))))
    have hline2 : HasDerivAt (fun t : ℝ => (a, v + t • h)) (0, h) 0 :=
      (hasDerivAt_const 0 a).prodMk hline_hd
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (a, v + t • h)) 0
      (by rw [zero_smul, add_zero]; exact (hcd.differentiableAt (by norm_num)).hasFDerivAt) hline2
    refine h1.congr_of_eventuallyEq ?_
    have hline_n : ContinuousAt (fun t : ℝ => ‖v + t • h‖) 0 :=
      continuous_norm.continuousAt.comp (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    filter_upwards [hline_n.eventually (gt_mem_nhds (by simpa only [zero_smul, add_zero] using hvR))] with t ht
    exact ((HasFDerivAt.comp_hasDerivAt (f := fun b : ℝ => (b, v + t • h)) a
      ((contDiffAt_graphU_five hL gp n a ht).differentiableAt (by norm_num)).hasFDerivAt
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a (v + t • h)))).deriv)
  have hlap_Uv : lap p Uv (-transOp p hL gp n a v (Fv h + Fu Uv)) := fun j => by
    have hev : ∀ᶠ t : ℝ in 𝓝 0,
        speed p n g a (v + t • h) * deriv (fun b => g.U b (v + t • h)) a j -
          F p n 0 (g.U a (v + t • h)) (v + t • h) j = -μ p j * g.U a (v + t • h) j := by
      have hline_n : ContinuousAt (fun t : ℝ => ‖v + t • h‖) 0 :=
        continuous_norm.continuousAt.comp (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
      filter_upwards [hline_n.eventually (gt_mem_nhds (by simpa only [zero_smul, add_zero] using hv))] with t ht
      exact (invariantAt_of_fluct_eq hL gp n g rfl ha ht).2.2.2.2.2 j
    have hprod := (hsp_d.mul ((coordCLM j).hasFDerivAt.comp_hasDerivAt 0 hUa_hd)).sub
      ((coordCLM j).hasFDerivAt.comp_hasDerivAt 0 hF_t)
    have hrhs := ((coordCLM j).hasFDerivAt.comp_hasDerivAt 0 hU_t).const_mul (-μ p j)
    have heq := (hprod.congr_of_eventuallyEq (hev.mono fun _ ht => ht.symm)).unique hrhs
    have hsp0 : speed p n g a (v + (0 : ℝ) • h) = 0 := by simpa only [zero_smul, add_zero] using hsp
    change avg (Fu Uv + Fv h) * deriv (fun b => g.U b (v + (0 : ℝ) • h)) a j +
        speed p n g a (v + (0 : ℝ) • h) * _ - (Fu Uv + Fv h) j = -μ p j * Uv j at heq
    have hUa0 : deriv (fun b => g.U b (v + (0 : ℝ) • h)) a j = Ua j := by simp only [zero_smul, add_zero, Ua]
    rw [hsp0, hUa0, zero_mul, add_zero] at heq
    simp only [transOp, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      lp.coeFn_neg, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
      Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq ⊢
    change -(Fv h j + Fu Uv j - avg (Fv h + Fu Uv) * Ua j) = -μ p j * Uv j
    rw [show avg (Fv h + Fu Uv) = avg (Fu Uv + Fv h) by rw [add_comm]]
    linarith only [heq]
  have hMfv_eq : mulXNeg1CLM p hL n (graphFv p hL gp n a v) (invQCLM p h) = invQCLM p (Fv h) :=
    (invQCLM_fderiv_F_v hL n hs_u hh).symm
  have hUv_eq : Uv = solveStableNeg1 hL gp n a v (invQCLM p (Fv h)) := by
    let A_op := -((negLapInv p hL).comp ((transOp p hL gp n a v).comp Fu))
    let rhs := -negLapInvNeg1 p hL (proj n (invQCLM p (Fv h))) +
      (inner ℝ (invQCLM p (Fv h)) (flat 1)) • negLapInv p hL Ua
    have hA : ‖A_op‖ ≤ 1 / 2 := by dsimp only [A_op]; rw [norm_neg]; exact norm_stableContr_le hL gp n ha hv
    have hFv_p : proj n (Fv h) = Fv h := by
      rw [show Fv h = fderiv ℝ (fun v' => F p n 0 u v') v h from rfl, fderiv_F_v_eq_mulX hL n hs_u, proj_idem]
    have hrhs_eq : rhs = negLapInv p hL (-transOp p hL gp n a v (Fv h)) := by
      have havg_Fv : inner ℝ (invQCLM p (Fv h)) (flat 1) = avg (Fv h) := by
        rw [← L2Inner_eq_inner_invQ, tsum_eq_single 0]
        · simp [coef, q_zero, flat_apply, avg]
        · intro j hj; simp [coef, flat_apply, hj]
      dsimp only [rhs]
      rw [← invQCLM_proj_comm, hFv_p, negLapInvNeg1_invQ, havg_Fv, ← map_neg, ← map_smul, ← map_add]
      congr 1; simp only [transOp, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]; abel
    have hfix : Uv = A_op Uv + rhs := by
      conv_lhs => rw [eq_negLapInv_of_lap hL hUv_avg hlap_Uv]
      rw [hrhs_eq]; dsimp only [A_op]
      rw [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← map_neg (negLapInv p hL), ← map_add (negLapInv p hL)]
      congr 1; rw [map_add]; abel
    have hA' : ‖-((negLapInv p hL).comp ((transOp p hL gp n a v).comp
        (fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v))))‖ ≤ 1 / 2 := hA
    dsimp only [solveStableNeg1]
    rw [dite_eq_left hA']
    exact linFix_unique hA' hfix
  have havg_inner : inner ℝ (flat 1) (invQCLM p (Fv h)) = avg (Fv h) := by
    rw [real_inner_comm, ← L2Inner_eq_inner_invQ, tsum_eq_single 0]
    · simp [coef, q_zero, flat_apply, avg]
    · intro j hj; simp [coef, flat_apply, hj]
  rw [← hsp_eq]
  change avg (Fu (solveStableNeg1CLM hL gp n a v (mulXNeg1CLM p hL n (graphFv p hL gp n a v) (invQCLM p h)))) +
      inner ℝ (flat 1) (mulXNeg1CLM p hL n (graphFv p hL gp n a v) (invQCLM p h)) = avg (Fu Uv + Fv h)
  rw [solveStableNeg1CLM_apply, hMfv_eq, ← hUv_eq, havg_inner]
  rfl

lemma norm_AvNeg1_le {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {a : ℝ} {v : X} {M_fv : ℝ} (ha : |a| < fc.fb.gp.A_g) (hv : ‖v‖ < fc.fb.gp.V_g)
    (hM_fv : 0 ≤ M_fv) (hFv : ‖graphFv p fc.fb.hL fc.fb.gp n a v‖ ≤ M_fv) :
    let C_s := 2 * (1 + (9 / 4) * (μ p 1)⁻¹)
    let C_m := ‖mulXCLM p fc.fb.hL‖
    ‖AvNeg1 fc n a v‖ ≤ (fc.fb.gp.C₁ * fc.fb.gp.R_g * C_s + 1) * C_m * M_fv := by
  intro C_s C_m
  let hL := fc.fb.hL; let gp := fc.fb.gp
  have hC_s : 0 < C_s := by have := mu_pos hL one_pos; positivity
  have hC_m : 0 ≤ C_m := norm_nonneg (mulXCLM p hL)
  have hC₁ : 0 < gp.C₁ := gp.hC₁_pos
  have hR : 0 < gp.R_g := gp.hR_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  dsimp only [AvNeg1]; simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, Real.norm_eq_abs]
  set Mξ := mulXNeg1CLM p hL n (graphFv p hL gp n a v) ξ
  set z := solveStableNeg1CLM hL gp n a v Mξ
  have hMξ : ‖Mξ‖ ≤ C_m * M_fv * ‖ξ‖ :=
    ((mulXNeg1CLM p hL n _).le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right ((norm_mulXNeg1CLM_le p hL n _).trans
        (mul_le_mul_of_nonneg_left hFv hC_m)) (norm_nonneg ξ))
  have hz : ‖z‖ ≤ C_s * C_m * M_fv * ‖ξ‖ :=
    ((solveStableNeg1CLM hL gp n a v).le_opNorm Mξ).trans
      ((mul_le_mul (norm_solveStableNeg1CLM_le hL gp n ha hv) hMξ (norm_nonneg _) hC_s.le).trans_eq (by ring))
  have h1 : |avg (fderiv ℝ (fun u' => F p n 0 u' v) ((buildChart fc n).U a v) z)| ≤
      gp.C₁ * gp.R_g * C_s * C_m * M_fv * ‖ξ‖ :=
    (lp.norm_apply_le_norm (by simp) _ 0).trans
      (((fderiv ℝ _ _).le_opNorm z).trans
        ((mul_le_mul (norm_fderiv_F_u_le_graph hL gp n ha hv) hz (norm_nonneg _) (by positivity)).trans_eq (by ring)))
  have h2 : |inner ℝ (flat 1) Mξ| ≤ C_m * M_fv * ‖ξ‖ :=
    (abs_real_inner_le_norm _ _).trans (by rw [FoldExit.Spectral.norm_flat, abs_one, one_mul]; exact hMξ)
  exact (abs_add_le _ _).trans (by
    have h1' : |avg (fderiv ℝ (fun u' => F p n 0 u' v) ((buildChart fc n).U a v) z)| +
        |inner ℝ (flat 1) Mξ| ≤
        (gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv * ‖ξ‖ := by linarith only [h1, h2]
    exact h1')

lemma AvNeg1_lip {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {a₁ a₂ : ℝ} {v₁ v₂ : X} {M_fv : ℝ}
    (ha₁ : |a₁| < fc.fb.gp.A_g) (hv₁ : ‖v₁‖ < fc.fb.gp.V_g)
    (ha₂ : |a₂| < fc.fb.gp.A_g) (hv₂ : ‖v₂‖ < fc.fb.gp.V_g)
    (hM_fv : 0 ≤ M_fv) (hFv₂ : ‖graphFv p fc.fb.hL fc.fb.gp n a₂ v₂‖ ≤ M_fv) :
    let hL := fc.fb.hL; let gp := fc.fb.gp; let g := buildChart fc n
    let Fu₁ := fderiv ℝ (fun u' => F p n 0 u' v₁) (g.U a₁ v₁)
    let Fu₂ := fderiv ℝ (fun u' => F p n 0 u' v₂) (g.U a₂ v₂)
    let Ua₁ := deriv (fun b => g.U b v₁) a₁; let Ua₂ := deriv (fun b => g.U b v₂) a₂
    let fv₁ := graphFv p hL gp n a₁ v₁; let fv₂ := graphFv p hL gp n a₂ v₂
    let C_s := 2 * (1 + (9 / 4) * (μ p 1)⁻¹)
    let C_m := ‖mulXCLM p hL‖
    ‖AvNeg1 fc n a₁ v₁ - AvNeg1 fc n a₂ v₂‖ ≤
      gp.C₁ * gp.R_g *
        (2 * (μ p 1)⁻¹ * ((9 / 4) * ‖Fu₁ - Fu₂‖ + (gp.C₁ * gp.R_g) * ‖Ua₁ - Ua₂‖) * (C_s * C_m * M_fv) +
         2 * (1 + (9 / 4) * (μ p 1)⁻¹) * C_m * ‖fv₁ - fv₂‖ +
         2 * (μ p 1)⁻¹ * C_m * M_fv * ‖Ua₁ - Ua₂‖) +
      ‖Fu₁ - Fu₂‖ * (C_s * C_m * M_fv) + C_m * ‖fv₁ - fv₂‖ := by
  intro hL gp g Fu₁ Fu₂ Ua₁ Ua₂ fv₁ fv₂ C_s C_m
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hC_s : 0 < C_s := by positivity
  have hC_m : 0 ≤ C_m := norm_nonneg (mulXCLM p hL)
  have hC₁R : 0 ≤ gp.C₁ * gp.R_g := mul_nonneg gp.hC₁_pos.le gp.hR_pos.le
  have hFu₁_bd : ‖Fu₁‖ ≤ gp.C₁ * gp.R_g := norm_fderiv_F_u_le_graph hL gp n ha₁ hv₁
  have hMfv_diff : ‖mulXNeg1CLM p hL n fv₁ - mulXNeg1CLM p hL n fv₂‖ ≤ C_m * ‖fv₁ - fv₂‖ := by
    have hsub : mulXNeg1CLM p hL n fv₁ - mulXNeg1CLM p hL n fv₂ = mulXNeg1CLM p hL n (fv₁ - fv₂) := by
      refine ContinuousLinearMap.ext fun ξ => ext_inner_right ℝ fun φ => ?_
      simp only [sub_apply, inner_sub_left, inner_sub_right, mulXNeg1CLM,
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply, map_sub]
    rw [hsub]; exact norm_mulXNeg1CLM_le p hL n (fv₁ - fv₂)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  set Mξ₁ := mulXNeg1CLM p hL n fv₁ ξ; set Mξ₂ := mulXNeg1CLM p hL n fv₂ ξ
  set z₁ := solveStableNeg1CLM hL gp n a₁ v₁ Mξ₁; set z₂ := solveStableNeg1CLM hL gp n a₂ v₂ Mξ₂
  have hMξ₂ : ‖Mξ₂‖ ≤ C_m * M_fv * ‖ξ‖ :=
    ((mulXNeg1CLM p hL n fv₂).le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right ((norm_mulXNeg1CLM_le p hL n fv₂).trans
        (mul_le_mul_of_nonneg_left hFv₂ hC_m)) (norm_nonneg ξ))
  have hMξ_sub : ‖Mξ₁ - Mξ₂‖ ≤ C_m * ‖fv₁ - fv₂‖ * ‖ξ‖ :=
    ((mulXNeg1CLM p hL n fv₁ - mulXNeg1CLM p hL n fv₂).le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right hMfv_diff (norm_nonneg ξ))
  have hz₂ : ‖z₂‖ ≤ C_s * C_m * M_fv * ‖ξ‖ :=
    ((solveStableNeg1CLM hL gp n a₂ v₂).le_opNorm Mξ₂).trans
      ((mul_le_mul (norm_solveStableNeg1CLM_le hL gp n ha₂ hv₂) hMξ₂ (norm_nonneg _) hC_s.le).trans_eq (by ring))
  have hz_sub : ‖z₁ - z₂‖ ≤
      (2 * (μ p 1)⁻¹ * ((9 / 4) * ‖Fu₁ - Fu₂‖ + (gp.C₁ * gp.R_g) * ‖Ua₁ - Ua₂‖) * (C_s * C_m * M_fv) +
       2 * (1 + (9 / 4) * (μ p 1)⁻¹) * C_m * ‖fv₁ - fv₂‖ +
       2 * (μ p 1)⁻¹ * C_m * M_fv * ‖Ua₁ - Ua₂‖) * ‖ξ‖ := by
    dsimp only [z₁, z₂]; rw [solveStableNeg1CLM_apply, solveStableNeg1CLM_apply]
    have h := solveStableNeg1_lip hL gp n ha₁ hv₁ ha₂ hv₂ (ξ₁ := Mξ₁) (ξ₂ := Mξ₂)
    dsimp only at h
    have hA_nn : 0 ≤ 2 * (μ p 1)⁻¹ * ((9 / 4) * ‖Fu₁ - Fu₂‖ + (gp.C₁ * gp.R_g) * ‖Ua₁ - Ua₂‖) := by positivity
    have h1' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMξ₂ hC_s.le) hA_nn
    have h2' := mul_le_mul_of_nonneg_left hMξ_sub (by positivity : 0 ≤ 2 * (1 + (9 / 4) * (μ p 1)⁻¹))
    have h3' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMξ₂ (by positivity : 0 ≤ 2 * (μ p 1)⁻¹)) (norm_nonneg (Ua₁ - Ua₂))
    change ‖solveStableNeg1 hL gp n a₁ v₁ Mξ₁ - solveStableNeg1 hL gp n a₂ v₂ Mξ₂‖ ≤ _
    change ‖solveStableNeg1 hL gp n a₁ v₁ Mξ₁ - solveStableNeg1 hL gp n a₂ v₂ Mξ₂‖ ≤
      2 * (μ p 1)⁻¹ * ((9 / 4) * ‖Fu₁ - Fu₂‖ + (gp.C₁ * gp.R_g) * ‖Ua₁ - Ua₂‖) * (C_s * ‖Mξ₂‖) +
      2 * (1 + (9 / 4) * (μ p 1)⁻¹) * ‖Mξ₁ - Mξ₂‖ +
      2 * (μ p 1)⁻¹ * ‖Mξ₂‖ * ‖Ua₁ - Ua₂‖ at h
    linarith only [h, h1', h2', h3']
  have heq : (AvNeg1 fc n a₁ v₁ - AvNeg1 fc n a₂ v₂) ξ =
      avg (Fu₁ (z₁ - z₂)) + avg ((Fu₁ - Fu₂) z₂) + inner ℝ (flat 1) (Mξ₁ - Mξ₂) := by
    rw [sub_apply]; dsimp only [AvNeg1]; simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [inner_sub_right]
    have : avgCLM (Fu₁ z₁) - avgCLM (Fu₂ z₂) = avgCLM (Fu₁ (z₁ - z₂)) + avgCLM ((Fu₁ - Fu₂) z₂) := by
      rw [← map_sub, ← map_add, map_sub]; simp [sub_apply]
    change (avgCLM (Fu₁ z₁) + inner ℝ (flat 1) Mξ₁) - (avgCLM (Fu₂ z₂) + inner ℝ (flat 1) Mξ₂) =
      (avgCLM (Fu₁ (z₁ - z₂)) + avgCLM ((Fu₁ - Fu₂) z₂)) + (inner ℝ (flat 1) Mξ₁ - inner ℝ (flat 1) Mξ₂)
    linarith only [this]
  rw [Real.norm_eq_abs, heq]
  have ha1 : |avg (Fu₁ (z₁ - z₂))| ≤ gp.C₁ * gp.R_g * ‖z₁ - z₂‖ :=
    (lp.norm_apply_le_norm (by simp) _ 0).trans
      ((Fu₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right hFu₁_bd (norm_nonneg _)))
  have ha2 : |avg ((Fu₁ - Fu₂) z₂)| ≤ ‖Fu₁ - Fu₂‖ * (C_s * C_m * M_fv) * ‖ξ‖ :=
    (lp.norm_apply_le_norm (by simp) _ 0).trans
      (((Fu₁ - Fu₂).le_opNorm z₂).trans ((mul_le_mul_of_nonneg_left hz₂ (norm_nonneg _)).trans_eq (by ring)))
  have ha3 : |inner ℝ (flat 1) (Mξ₁ - Mξ₂)| ≤ C_m * ‖fv₁ - fv₂‖ * ‖ξ‖ :=
    (abs_real_inner_le_norm _ _).trans (by rw [FoldExit.Spectral.norm_flat, abs_one, one_mul]; exact hMξ_sub)
  have htri := (abs_add_le (avg (Fu₁ (z₁ - z₂)) + avg ((Fu₁ - Fu₂) z₂)) (inner ℝ (flat 1) (Mξ₁ - Mξ₂))).trans
    (add_le_add (abs_add_le (avg (Fu₁ (z₁ - z₂))) (avg ((Fu₁ - Fu₂) z₂))) le_rfl)
  linarith only [htri, ha1, ha2, ha3, mul_le_mul_of_nonneg_left hz_sub hC₁R]

/-! ### 4. Fold-contact identities: `fderiv height`, `ν`, and `κ` -/

lemma fold_point_spec {p : Model} (fc : FoldChartParams p) (n : ℕ) {z : X}
    (hzp : proj n z = z) (hz0 : avg z = 0) (hzZ : ‖z‖ < fc.Z_c) :
    let g := buildChart fc n
    let vf := flat (g.hgt (g.fold z) z) + z
    inside n g vf ∧ |g.fold z| < fc.A_c ∧ speed p n g (g.fold z) vf = 0 ∧
    deriv (fun b => speed p n g b vf) (g.fold z) = 0 ∧
    fderiv ℝ (speed p n g (g.fold z)) vf (flat 1) < 0 := by
  intro g vf
  have hch : chartOK p n g ⟨0, 0, 0, 0⟩ := chartOK_buildChart fc n (by simpa using fc.hA_pos) fc.hV_pos
  have hmc := hch.2.2.2.2.2.1 z hzp hz0 hzZ
  have hspec := hmc.2.2.2 (g.fold z) hmc.1
  have hvf_in : inside n g vf := hspec.1
  have hsp : speed p n g (g.fold z) vf = 0 := hspec.2.1
  have hda : deriv (fun b => speed p n g b vf) (g.fold z) = 0 := by
    rw [speed_deriv_a_eq fc n hmc.1 hvf_in hsp]
    have hQv : Q vf = z := by
      ext j; simp only [vf, Q_apply, lp.coeFn_add, Pi.add_apply, flat_apply]
      by_cases hj : j = 0
      · simp [hj, show z 0 = 0 from hz0]
      · simp [hj]
    rw [hQv, hmc.2.1, mul_zero]
  exact ⟨hvf_in, hmc.1, hsp, hda, (hch.2.2.2.2.2.2 vf hvf_in (g.fold z) hmc.1).2.2⟩

private lemma fderiv_height_vanish_on_fold {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v h : X} (hv : inside n (buildChart fc n) v) (hh : proj n h = h) :
    let g := buildChart fc n
    let vf := flat (g.hgt (g.fold (Q v)) (Q v)) + Q v
    let a_f := g.fold (Q v)
    fderiv ℝ (speed p n g a_f) vf
      (flat (fderiv ℝ (fun z => g.hgt (g.fold z) z) (Q v) (Q h)) + Q h) = 0 := by
  intro g vf a_f
  have hQp : proj n (Q v) = Q v := by
    ext j; simp only [proj_apply, Q_apply]
    by_cases hj : j = 0
    · simp [hj]
    · by_cases hm : n = 0 ∨ j < n
      · simp [hm, hj]
      · have h0 : v j = 0 := by rw [← hv.1, proj_apply, ite_eq_right hm]
        simp [hm, hj, h0]
  have hQ0 : avg (Q v) = 0 := by simp [Q, avg, flat_apply]
  have hQhp : proj n (Q h) = Q h := by
    ext j; simp only [proj_apply, Q_apply]
    by_cases hj : j = 0
    · simp [hj]
    · by_cases hm : n = 0 ∨ j < n
      · simp [hm, hj]
      · have h0 : h j = 0 := by rw [← hh, proj_apply, ite_eq_right hm]
        simp [hm, hj, h0]
  have hQh0 : avg (Q h) = 0 := by simp [Q, avg, flat_apply]
  have hch : chartOK p n g ⟨0, 0, 0, 0⟩ := chartOK_buildChart fc n (by simpa using fc.hA_pos) fc.hV_pos
  have hmc := hch.2.2.2.2.2.1 (Q v) hQp hQ0 hv.2.2
  have ⟨hvf_in, haf_A, _, hda_fold, _⟩ := fold_point_spec fc n hQp hQ0 hv.2.2
  have haf_0 : |a_f| < fc.fb.A₀ := by change |a_f| < fc.A_c at haf_A; linarith only [haf_A, fc.hA_eq, fc.fb.hA₀_pos]
  have hvf_0 : ‖vf‖ < fc.fb.V₀ := by have h1 : ‖vf‖ < fc.V_c := hvf_in.2.1; linarith only [h1, fc.hV_eq, fc.fb.hV₀_pos]
  have hfold_cd : ContDiffAt ℝ 2 g.fold (Q v) := hmc.2.2.1
  have hmin_cd : ContDiffAt ℝ 2 (fun z => g.hgt (g.fold z) z) (Q v) :=
    ContDiffAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun z : X => (g.fold z, z)) (Q v)
      (hmc.2.2.2 a_f haf_A).2.2.1 (hfold_cd.prodMk contDiffAt_id)
  have hsp_cd : DifferentiableAt ℝ (fun q : ℝ × X => speed p n g q.1 q.2) (a_f, vf) :=
    (contDiffAt_speed_five_chart fc n haf_0 hvf_0).differentiableAt (by norm_num)
  let γ : ℝ → X := fun t => flat (g.hgt (g.fold (Q v + t • Q h)) (Q v + t • Q h)) + (Q v + t • Q h)
  have hline_Q : HasDerivAt (fun t : ℝ => Q v + t • Q h) (Q h) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Q h)).const_add (Q v)
  have hmin_t : HasDerivAt (fun t : ℝ => g.hgt (g.fold (Q v + t • Q h)) (Q v + t • Q h))
      (fderiv ℝ (fun z => g.hgt (g.fold z) z) (Q v) (Q h)) 0 := by
    have hd' : HasFDerivAt (fun z => g.hgt (g.fold z) z)
        (fderiv ℝ (fun z => g.hgt (g.fold z) z) (Q v)) (Q v + (0 : ℝ) • Q h) := by
      rw [zero_smul, add_zero]; exact (hmin_cd.differentiableAt (by norm_num)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => Q v + t • Q h) 0 hd' hline_Q
  have hγ_t : HasDerivAt γ (flat (fderiv ℝ (fun z => g.hgt (g.fold z) z) (Q v) (Q h)) + Q h) 0 :=
    (Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt 0 hmin_t).add hline_Q
  have haf_t : HasDerivAt (fun t : ℝ => g.fold (Q v + t • Q h)) (fderiv ℝ g.fold (Q v) (Q h)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => Q v + t • Q h) 0
      (by rw [zero_smul, add_zero]; exact (hfold_cd.differentiableAt (by norm_num)).hasFDerivAt) hline_Q
  have hzero_ev : ∀ᶠ t : ℝ in 𝓝 0, speed p n g (g.fold (Q v + t • Q h)) (γ t) = 0 := by
    have hc_z : ContinuousAt (fun t : ℝ => ‖Q v + t • Q h‖) 0 :=
      continuous_norm.continuousAt.comp (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    filter_upwards [hc_z.eventually (gt_mem_nhds (by simpa only [zero_smul, add_zero] using hv.2.2))] with t ht
    have hpt : proj n (Q v + t • Q h) = Q v + t • Q h := by
      rw [← projCLM_eq_proj, map_add, map_smul, projCLM_eq_proj, projCLM_eq_proj, hQp, hQhp]
    have ha0' : avg (Q v + t • Q h) = 0 := by
      change avgCLM (Q v + t • Q h) = 0; rw [map_add, map_smul, smul_eq_mul]
      change avg (Q v) + t * avg (Q h) = 0; rw [hQ0, hQh0]; ring
    exact (fold_point_spec fc n hpt ha0' ht).2.2.1
  have hcomp_d := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (g.fold (Q v + t • Q h), γ t)) 0
    (by simpa [a_f, vf, γ] using hsp_cd.hasFDerivAt) (haf_t.prodMk hγ_t)
  have hderiv0 := (hcomp_d.congr_of_eventuallyEq (hzero_ev.mono fun _ ht => ht.symm)).unique (hasDerivAt_const 0 0)
  have hsplit : (fderiv ℝ g.fold (Q v) (Q h), flat (fderiv ℝ (fun z => g.hgt (g.fold z) z) (Q v) (Q h)) + Q h) =
      fderiv ℝ g.fold (Q v) (Q h) • ((1 : ℝ), (0 : X)) +
      ((0 : ℝ), flat (fderiv ℝ (fun z => g.hgt (g.fold z) z) (Q v) (Q h)) + Q h) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul] at hderiv0
  have hda_0 : fderiv ℝ (fun q : ℝ × X => speed p n g q.1 q.2) (a_f, vf) (1, 0) = 0 := by
    have h1 := (HasFDerivAt.comp_hasDerivAt (f := fun b : ℝ => (b, vf)) a_f
      hsp_cd.hasFDerivAt ((hasDerivAt_id a_f).prodMk (hasDerivAt_const a_f vf))).deriv
    change deriv (fun b => speed p n g b vf) a_f = fderiv ℝ (fun q : ℝ × X => speed p n g q.1 q.2) (a_f, vf) (1, 0) at h1
    rw [← h1]; exact hda_fold
  rw [hda_0, mul_zero, zero_add] at hderiv0
  have hdv_eq : fderiv ℝ (fun q : ℝ × X => speed p n g q.1 q.2) (a_f, vf)
      (0, flat (fderiv ℝ (fun z => g.hgt (g.fold z) z) (Q v) (Q h)) + Q h) =
      fderiv ℝ (speed p n g a_f) vf (flat (fderiv ℝ (fun z => g.hgt (g.fold z) z) (Q v) (Q h)) + Q h) := by
    have hinr : HasFDerivAt (fun v' : X => (a_f, v')) (ContinuousLinearMap.inr ℝ ℝ X) vf :=
      (hasFDerivAt_const a_f vf).prodMk (hasFDerivAt_id vf)
    have h := (hsp_cd.hasFDerivAt.comp (g := fun q : ℝ × X => speed p n g q.1 q.2)
      (f := fun v' : X => (a_f, v')) vf hinr).fderiv
    exact (congrArg (fun T : X →L[ℝ] ℝ => T _) h).symm
  rwa [hdv_eq] at hderiv0

lemma fderiv_height_eq_AvNeg1 {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v h : X} (hv : inside n (buildChart fc n) v) (hh : proj n h = h) :
    let g := buildChart fc n
    let vf := flat (g.hgt (g.fold (Q v)) (Q v)) + Q v
    let a_f := g.fold (Q v)
    HasFDerivAt g.height (fderiv ℝ g.height v) v ∧
    fderiv ℝ g.height v h =
      AvNeg1 fc n a_f vf (invQCLM p h) / fderiv ℝ (speed p n g a_f) vf (flat 1) := by
  intro g vf a_f
  have hch : chartOK p n g ⟨0, 0, 0, 0⟩ := chartOK_buildChart fc n (by simpa using fc.hA_pos) fc.hV_pos
  have hQp : proj n (Q v) = Q v := by
    ext j; simp only [proj_apply, Q_apply]
    by_cases hj : j = 0
    · simp [hj]
    · by_cases hm : n = 0 ∨ j < n
      · simp [hm, hj]
      · have h0 : v j = 0 := by rw [← hv.1, proj_apply, ite_eq_right hm]
        simp [hm, hj, h0]
  have hQ0 : avg (Q v) = 0 := by simp [Q, avg, flat_apply]
  have hmc := hch.2.2.2.2.2.1 (Q v) hQp hQ0 hv.2.2
  have ⟨hvf_in, haf_A, hsp, _, hdv_neg⟩ := fold_point_spec fc n hQp hQ0 hv.2.2
  have haf_0 : |a_f| < fc.fb.A₀ := by change |a_f| < fc.A_c at haf_A; linarith only [haf_A, fc.hA_eq, fc.fb.hA₀_pos]
  have hvf_0 : ‖vf‖ < fc.fb.V₀ := by have h1 : ‖vf‖ < fc.V_c := hvf_in.2.1; linarith only [h1, fc.hV_eq, fc.fb.hV₀_pos]
  have hmin_cd : ContDiffAt ℝ 2 (fun z => g.hgt (g.fold z) z) (Q v) :=
    ContDiffAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun z : X => (g.fold z, z)) (Q v)
      (hmc.2.2.2 a_f haf_A).2.2.1 (hmc.2.2.1.prodMk contDiffAt_id)
  have hQ_d : HasFDerivAt Q QCLM v := by
    have heq : (Q : X → X) = QCLM := funext fun x => (QCLM_eq_Q x).symm
    exact heq ▸ QCLM.hasFDerivAt
  have hht_hd : HasFDerivAt g.height (avgCLM - (fderiv ℝ (fun z => g.hgt (g.fold z) z) (Q v)).comp QCLM) v :=
    avgCLM.hasFDerivAt.sub ((hmin_cd.differentiableAt (by norm_num)).hasFDerivAt.comp v hQ_d)
  refine ⟨hht_hd.fderiv ▸ hht_hd, ?_⟩
  set dh := fderiv ℝ g.height v h
  have hdh_eq : dh = avg h - fderiv ℝ (fun z => g.hgt (g.fold z) z) (Q v) (Q h) := by
    simp only [dh, hht_hd.fderiv, sub_apply, ContinuousLinearMap.comp_apply, QCLM_eq_Q]; rfl
  have hderiv0 := fderiv_height_vanish_on_fold fc n hv hh
  have hfl_h : fderiv ℝ (speed p n g a_f) vf h =
      fderiv ℝ (speed p n g a_f) vf (flat 1) * dh := by
    have hsub : h - (flat (fderiv ℝ (fun z => g.hgt (g.fold z) z) (Q v) (Q h)) + Q h) = dh • flat 1 := by
      ext j
      have hh0 : flat (avg h) j + Q h j = h j := congrArg (fun x : X => x j) (by simp [Q] : flat (avg h) + Q h = h)
      simp only [dh, hdh_eq, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, flat_apply] at hh0 ⊢
      by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, mul_one, mul_zero, zero_add] at hh0 ⊢ <;>
        linarith only [hh0]
    have := congrArg (fderiv ℝ (speed p n g a_f) vf) hsub
    rw [map_sub, map_smul, smul_eq_mul, hderiv0, sub_zero, mul_comm] at this
    exact this
  have hAv_eq := AvNeg1_invQ_eq_fderiv_speed fc n
    (lt_of_lt_of_le haf_0 fc.fb.hA₀_le) (lt_of_lt_of_le hvf_0 fc.fb.hV₀_le) hsp hh
  rw [hAv_eq, hfl_h, mul_div_cancel_left₀ _ hdv_neg.ne]

lemma nu_eq_mul_height_deriv {p : Model} (fc : FoldChartParams p) (n : ℕ)
    (r : Contact) (hv : inside n (buildChart fc n) r.v) (hh0 : (buildChart fc n).height r.v = 0)
    (hVp : proj n r.V = r.V) :
    let g := buildChart fc n
    ν p n g r = (-fderiv ℝ (speed p n g (critical g r)) r.v (flat 1)) *
      (-fderiv ℝ g.height r.v r.V) := by
  intro g
  have hvf_eq : flat (g.hgt (g.fold (Q r.v)) (Q r.v)) + Q r.v = r.v := by
    have hav : avg r.v = g.hgt (g.fold (Q r.v)) (Q r.v) := by
      change avg r.v - g.hgt (g.fold (Q r.v)) (Q r.v) = 0 at hh0; linarith only [hh0]
    rw [← hav]; simp [Q]
  have hQp : proj n (Q r.v) = Q r.v := by
    ext j; simp only [proj_apply, Q_apply]
    by_cases hj : j = 0
    · simp [hj]
    · by_cases hm : n = 0 ∨ j < n
      · simp [hm, hj]
      · have h0 : r.v j = 0 := by rw [← hv.1, proj_apply, ite_eq_right hm]
        simp [hm, hj, h0]
  have hQ0 : avg (Q r.v) = 0 := by simp [Q, avg, flat_apply]
  have ⟨_, haf_A, hsp, _, hdv_neg⟩ := fold_point_spec fc n hQp hQ0 hv.2.2
  rw [hvf_eq] at hsp hdv_neg
  have haf_0 : |critical g r| < fc.fb.A₀ := by
    have h1 : |critical g r| < fc.A_c := haf_A; linarith only [h1, fc.hA_eq, fc.fb.hA₀_pos]
  have hv_0 : ‖r.v‖ < fc.fb.V₀ := by
    have h1 : ‖r.v‖ < fc.V_c := hv.2.1; linarith only [h1, fc.hV_eq, fc.fb.hV₀_pos]
  have hht := (fderiv_height_eq_AvNeg1 fc n hv hVp).2
  change fderiv ℝ g.height r.v r.V =
    AvNeg1 fc n (critical g r) (flat (g.hgt (g.fold (Q r.v)) (Q r.v)) + Q r.v) (invQCLM p r.V) /
      fderiv ℝ (speed p n g (critical g r)) (flat (g.hgt (g.fold (Q r.v)) (Q r.v)) + Q r.v) (flat 1) at hht
  rw [hvf_eq, AvNeg1_invQ_eq_fderiv_speed fc n
    (lt_of_lt_of_le haf_0 fc.fb.hA₀_le) (lt_of_lt_of_le hv_0 fc.fb.hV₀_le) hsp hVp] at hht
  change fderiv ℝ (speed p n g (critical g r)) r.v r.V = _
  rw [hht, neg_mul_neg]; exact (mul_div_cancel₀ _ hdv_neg.ne).symm

lemma two_kappa_eq_mul_hgt_d2 {p : Model} (fc : FoldChartParams p) (n : ℕ)
    (r : Contact) (hv : inside n (buildChart fc n) r.v) (hh0 : (buildChart fc n).height r.v = 0) :
    let g := buildChart fc n
    2 * κ p n g r = (-fderiv ℝ (speed p n g (critical g r)) r.v (flat 1)) *
      iteratedDeriv 2 (fun b => g.hgt b (Q r.v)) (critical g r) := by
  intro g
  set a := critical g r
  have hch : chartOK p n g ⟨0, 0, 0, 0⟩ := chartOK_buildChart fc n (by simpa using fc.hA_pos) fc.hV_pos
  have hQp : proj n (Q r.v) = Q r.v := by
    ext j; simp only [proj_apply, Q_apply]
    by_cases hj : j = 0
    · simp [hj]
    · by_cases hm : n = 0 ∨ j < n
      · simp [hm, hj]
      · have h0 : r.v j = 0 := by rw [← hv.1, proj_apply, ite_eq_right hm]
        simp [hm, hj, h0]
  have hQ0 : avg (Q r.v) = 0 := by simp [Q, avg, flat_apply]
  have hmc := hch.2.2.2.2.2.1 (Q r.v) hQp hQ0 hv.2.2
  have ha_Ac : |a| < fc.A_c := hmc.1
  have ha_0 : |a| < fc.fb.A₀ := by linarith only [ha_Ac, fc.hA_eq, fc.fb.hA₀_pos]
  have hv_0 : ‖r.v‖ < fc.fb.V₀ := by
    have h1 : ‖r.v‖ < fc.V_c := hv.2.1; linarith only [h1, fc.hV_eq, fc.fb.hV₀_pos]
  have havg_eq : avg r.v = g.hgt a (Q r.v) := by
    change avg r.v - g.hgt a (Q r.v) = 0 at hh0; linarith only [hh0]
  have hsp_eq : speed p n g a r.v = 0 :=
    ((hch.2.2.2.2.2.2 r.v hv a ha_Ac).2.1).mpr havg_eq
  have hcd_h : ContDiffAt ℝ 2 (fun b => g.hgt b (Q r.v)) a :=
    ((chart_hgt_contDiffAt fc n ha_0 hv.2.2).comp a (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num)
  have hcd_s : ContDiffAt ℝ 2 (fun b => speed p n g b r.v) a :=
    ((contDiffAt_speed_five_chart fc n ha_0 hv_0).comp a (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num)
  let Φ : ℝ → ℝ := fun b => fderiv ℝ (speed p n g b) (flat (g.hgt b (Q r.v)) + Q r.v) (flat 1)
  have hΦ_c : ContinuousAt Φ a := by
    have h1 := ((contDiffAt_speed_five_chart fc n ha_0 hv_0).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 5)).continuousAt.clm_apply (continuousAt_const (y := ((0 : ℝ), flat 1)))
    have hγ : ContinuousAt (fun b : ℝ => (b, flat (g.hgt b (Q r.v)) + Q r.v)) a :=
      continuousAt_id.prodMk ((Geometry.flatCLM.continuous.continuousAt.comp hcd_h.continuousAt).add continuousAt_const)
    have hcomp := ContinuousAt.comp
      (g := fun q : ℝ × X => fderiv ℝ (fun z : ℝ × X => speed p n g z.1 z.2) q (0, flat 1))
      (f := fun b : ℝ => (b, flat (g.hgt b (Q r.v)) + Q r.v))
      (by simpa only [show flat (g.hgt a (Q r.v)) + Q r.v = r.v by rw [← havg_eq]; simp [Q]] using h1) hγ
    refine hcomp.congr ?_
    filter_upwards [(continuous_abs.continuousAt (x := a)).eventually (gt_mem_nhds ha_0),
      hcd_h.continuousAt.eventually (by
        have hnv : ‖flat (g.hgt a (Q r.v)) + Q r.v‖ < fc.fb.V₀ := by
          rw [← havg_eq]; simpa [Q] using hv_0
        exact (continuous_norm.continuousAt.comp
          (Geometry.flatCLM.continuous.continuousAt.add continuousAt_const)).eventually (gt_mem_nhds hnv))] with b hb hbv
    have hb_cd := (contDiffAt_speed_five_chart fc n hb hbv).differentiableAt (by norm_num)
    have hinr : HasFDerivAt (fun v' : X => (b, v')) (ContinuousLinearMap.inr ℝ ℝ X) (flat (g.hgt b (Q r.v)) + Q r.v) :=
      (hasFDerivAt_const b _).prodMk (hasFDerivAt_id _)
    exact (congrArg (fun T : X →L[ℝ] ℝ => T (flat 1)) (hb_cd.hasFDerivAt.comp _ hinr).fderiv).symm
  have hΦ_a : Φ a = fderiv ℝ (speed p n g a) r.v (flat 1) := by
    dsimp only [Φ]; rw [← havg_eq]; simp [Q]
  -- Define `I(b) := ∫ s in 0..1, fderiv_v speed(b, flat (h b + s * (h a - h b)) + Q r.v) (flat 1)`.
  let h : ℝ → ℝ := fun b => g.hgt b (Q r.v)
  let Φ2 : ℝ → ℝ → ℝ := fun b t => fderiv ℝ (fun q : ℝ × X => speed p n g q.1 q.2) (b, flat t + Q r.v) (0, flat 1)
  have hΦ2_c : ContinuousAt (Function.uncurry Φ2) (a, h a) := by
    have hpt : (a, flat (h a) + Q r.v) = (a, r.v) := by rw [show h a = avg r.v from havg_eq.symm]; simp [Q]
    have h1 := ((contDiffAt_speed_five_chart fc n ha_0 hv_0).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 5)).continuousAt.clm_apply (continuousAt_const (y := ((0 : ℝ), flat 1)))
    have hmap : ContinuousAt (fun q : ℝ × ℝ => (q.1, flat q.2 + Q r.v)) (a, h a) :=
      continuousAt_fst.prodMk ((Geometry.flatCLM.continuous.continuousAt.comp continuousAt_snd).add continuousAt_const)
    exact ContinuousAt.comp
      (g := fun q : ℝ × X => fderiv ℝ (fun z : ℝ × X => speed p n g z.1 z.2) q (0, flat 1))
      (f := fun q : ℝ × ℝ => (q.1, flat q.2 + Q r.v)) (hpt ▸ h1) hmap
  have hΦ2_a : Φ2 a (h a) = Φ a := by
    have hpt : flat (h a) + Q r.v = r.v := by rw [show h a = avg r.v from havg_eq.symm]; simp [Q]
    dsimp only [Φ2, Φ]; rw [hpt]
    have hd := (contDiffAt_speed_five_chart fc n ha_0 hv_0).differentiableAt (by norm_num)
    have hinr : HasFDerivAt (fun v' : X => (a, v')) (ContinuousLinearMap.inr ℝ ℝ X) r.v :=
      (hasFDerivAt_const a r.v).prodMk (hasFDerivAt_id r.v)
    exact (congrArg (fun T : X →L[ℝ] ℝ => T (flat 1)) (hd.hasFDerivAt.comp r.v hinr).fderiv).symm
  -- For any `C²` scalar function `f` with `f a = 0` and `f' a = 0`, `f b / (b - a)^2 → f'' a / 2`:
  have htaylor2 : ∀ f : ℝ → ℝ, ContDiffAt ℝ 2 f a → f a = 0 → deriv f a = 0 →
      Tendsto (fun b => f b / (b - a) ^ 2) (𝓝[≠] a) (𝓝 (iteratedDeriv 2 f a / 2)) := by
    intro f hcf hf0 hf1
    have hcd1 : ContDiffAt ℝ 1 (deriv f) a :=
      (hcf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
    have hd2 : HasDerivAt (deriv f) (iteratedDeriv 2 f a) a := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
      exact (hcd1.differentiableAt (by norm_num)).hasDerivAt
    have hlim1 : Tendsto (fun b => deriv f b / (b - a)) (𝓝[≠] a) (𝓝 (iteratedDeriv 2 f a)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd2).congr'
        (by filter_upwards [self_mem_nhdsWithin] with b _; simp [slope_def_field, hf1])
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim1 (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.mp (hcf.eventually (by simp))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hb hbd => ?_⟩
    rw [Real.dist_eq] at hbd ⊢
    have hba : b ≠ a := hb
    set c := iteratedDeriv 2 f a
    let ψ : ℝ → ℝ := fun t => f t - (c / 2) * (t - a) ^ 2
    have hψ_d : ∀ t ∈ uIcc a b, HasDerivAt ψ (deriv f t - c * (t - a)) t := fun t ht => by
      have hdt : |t - a| < δ₂ := by
        rcases le_total a b with hle | hle
        · rw [uIcc_of_le hle] at ht; rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
          rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_ne hle hba.symm))] at hbd
          exact lt_of_le_of_lt (by linarith only [ht.2]) (lt_of_lt_of_le hbd (min_le_right _ _))
        · rw [uIcc_of_ge hle] at ht; rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
          rw [abs_of_neg (sub_neg.mpr (lt_of_le_of_ne hle hba))] at hbd
          exact lt_of_le_of_lt (by linarith only [ht.1]) (lt_of_lt_of_le hbd (min_le_right _ _))
      have hf_t := ((h2 (by rwa [Real.dist_eq] : dist t a < δ₂)).differentiableAt (by norm_num)).hasDerivAt
      have hsq_t : HasDerivAt (fun s => (c / 2) * (s - a) ^ 2) (c * (t - a)) t :=
        ((((hasDerivAt_id t).sub_const a).pow 2).const_mul (c / 2)).congr_deriv (by simp; ring)
      exact hf_t.sub hsq_t
    have hψ_bd : ∀ t ∈ Ioo (min a b) (max a b), |deriv f t - c * (t - a)| ≤ (ε / 2) * |t - a| := fun t ht => by
      have hta_ne : t ≠ a := by
        rcases le_total a b with hle | hle
        · rw [min_eq_left hle] at ht; exact ne_of_gt ht.1
        · rw [max_eq_left hle] at ht; exact ne_of_lt ht.2
      have hta_lt : dist t a < δ₁ := by
        rw [Real.dist_eq]
        rcases le_total a b with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at ht; rw [abs_of_pos (sub_pos.mpr ht.1)]
          rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_ne hle hba.symm))] at hbd
          linarith [ht.2, hbd, min_le_left δ₁ δ₂]
        · rw [min_eq_right hle, max_eq_left hle] at ht; rw [abs_of_neg (sub_neg.mpr ht.2)]
          rw [abs_of_neg (sub_neg.mpr (lt_of_le_of_ne hle hba))] at hbd
          linarith [ht.1, hbd, min_le_left δ₁ δ₂]
      have hq := h1 hta_ne hta_lt
      rw [Real.dist_eq] at hq
      have hta_p : 0 < |t - a| := abs_pos.mpr (sub_ne_zero.mpr hta_ne)
      have := mul_lt_mul_of_pos_right hq hta_p
      rw [show |deriv f t / (t - a) - c| * |t - a| = |deriv f t - c * (t - a)| by
        rw [← abs_mul, sub_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hta_ne)]] at this
      exact this.le
    have hmvt := (convex_Icc (min a b) (max a b)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ) (f' := fun t => deriv f t - c * (t - a))
      (s := Icc (min a b) (max a b)) (C := (ε / 2) * |b - a|)
      (fun t ht => (hψ_d t (by rwa [← Set.Icc_min_max])).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        by_cases ht_eq : t = min a b
        · rw [ht_eq]; rcases le_total a b with hle | hle
          · rw [min_eq_left hle, sub_self, hf1, mul_zero, sub_zero, abs_zero]; positivity
          · rw [min_eq_right hle]
            have hq := h1 hba (lt_of_lt_of_le hbd (min_le_left _ _))
            rw [Real.dist_eq] at hq
            have hba_p : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hba)
            have := mul_lt_mul_of_pos_right hq hba_p
            rw [← abs_mul, sub_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hba)] at this; exact this.le
        · by_cases ht_eq2 : t = max a b
          · rw [ht_eq2]; rcases le_total a b with hle | hle
            · rw [max_eq_right hle]
              have hq := h1 hba (lt_of_lt_of_le hbd (min_le_left _ _))
              rw [Real.dist_eq] at hq
              have hba_p : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hba)
              have := mul_lt_mul_of_pos_right hq hba_p
              rw [← abs_mul, sub_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hba)] at this; exact this.le
            · rw [max_eq_left hle, sub_self, hf1, mul_zero, sub_zero, abs_zero]; positivity
          · have hto : t ∈ Ioo (min a b) (max a b) := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht_eq), lt_of_le_of_ne ht.2 ht_eq2⟩
            refine (hψ_bd t hto).trans (mul_le_mul_of_nonneg_left ?_ (half_pos hε).le)
            rcases le_total a b with hle | hle
            · rw [min_eq_left hle, max_eq_right hle] at hto; rw [abs_of_pos (sub_pos.mpr hto.1), abs_of_pos (sub_pos.mpr (lt_of_le_of_ne hle hba.symm))]; linarith [hto.2]
            · rw [min_eq_right hle, max_eq_left hle] at hto; rw [abs_of_neg (sub_neg.mpr hto.2), abs_of_neg (sub_neg.mpr (lt_of_le_of_ne hle hba))]; linarith [hto.1])
      (x := a) (y := b)
      ⟨min_le_left a b, le_max_left a b⟩
      ⟨min_le_right a b, le_max_right a b⟩
    rw [show ψ a = 0 by simp [ψ, hf0], sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hlt_sq : |ψ b| < ε * (b - a) ^ 2 := by
      have hsq_p : 0 < (b - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hba)
      have hle_sq : |ψ b| ≤ (ε / 2) * (b - a) ^ 2 := by
        simpa only [mul_assoc, ← sq, sq_abs] using hmvt
      nlinarith only [hle_sq, hε, hsq_p]
    rw [show f b / (b - a) ^ 2 - c / 2 = ψ b / (b - a) ^ 2 by dsimp only [ψ]; field_simp [sub_ne_zero.mpr hba],
      abs_div, abs_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hba))]
    exact (div_lt_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hba))).mpr hlt_sq
  -- Even cleaner: prove `speed(b, r.v) = (h a - h b) * R(b)` with `R(b) → Φ a`:
  have hda_0 : deriv (fun b => g.hgt b (Q r.v)) a = 0 := hmc.2.1
  have hratio_s := htaylor2 (fun b => speed p n g b r.v) hcd_s hsp_eq
    (by rw [speed_deriv_a_eq fc n ha_Ac hv hsp_eq, hda_0, mul_zero])
  have hratio_h := htaylor2 (fun b => h b - h a) (hcd_h.sub contDiffAt_const) (sub_self _)
    (by rw [deriv_sub_const]; exact hda_0)
  have h2h : iteratedDeriv 2 (fun b => h b - h a) a = iteratedDeriv 2 h a := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    simp
  rw [h2h] at hratio_h
  have hlim_quot : Tendsto (fun b => speed p n g b r.v / (b - a) ^ 2) (𝓝[≠] a)
      (𝓝 (-Φ a * (iteratedDeriv 2 h a / 2))) := by
    have hmul : Tendsto (fun b => -(Φ a) * ((h b - h a) / (b - a) ^ 2)) (𝓝[≠] a)
        (𝓝 (-Φ a * (iteratedDeriv 2 h a / 2))) := hratio_h.const_mul (-Φ a)
    have hdiff : Tendsto (fun b => (speed p n g b r.v - Φ a * (h a - h b)) / (b - a) ^ 2) (𝓝[≠] a) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      have hh2_p : 0 < iteratedDeriv 2 h a := (hmc.2.2.2 a ha_Ac).2.2.2.1
      set ε_φ := ε / (iteratedDeriv 2 h a + 1)
      have hε_φ : 0 < ε_φ := by positivity
      obtain ⟨δ₁, hδ₁, hφ_bd⟩ := Metric.continuousAt_iff.mp hΦ2_c ε_φ hε_φ
      obtain ⟨δ₂, hδ₂, hh_q⟩ := Metric.tendsto_nhdsWithin_nhds.mp hratio_h 1 one_pos
      obtain ⟨δ₃, hδ₃, ha_bd⟩ := Metric.eventually_nhds_iff.mp
        ((continuous_abs.continuousAt (x := a)).eventually (gt_mem_nhds ha_Ac))
      obtain ⟨δ₄, hδ₄, hh_c_bd⟩ := Metric.continuousAt_iff.mp hcd_h.continuousAt (δ₁ / 2) (by positivity)
      refine ⟨min δ₁ (min δ₂ (min δ₃ δ₄)), lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄)), fun b hb hbd => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hbd1 : |b - a| < δ₁ := by rw [Real.dist_eq] at hbd; exact lt_of_lt_of_le hbd (min_le_left _ _)
      have hbd2 : dist b a < δ₂ := lt_of_lt_of_le hbd ((min_le_right _ _).trans (min_le_left _ _))
      have hbd3 : dist b a < δ₃ := lt_of_lt_of_le hbd ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hbd4 : dist b a < δ₄ := lt_of_lt_of_le hbd ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hb_Ac : |b| < fc.A_c := ha_bd hbd3
      have hb_0 : |b| < fc.fb.A₀ := by linarith only [hb_Ac, fc.hA_eq, fc.fb.hA₀_pos]
      have hsp_b0 : speed p n g b (flat (h b) + Q r.v) = 0 := (hmc.2.2.2 b hb_Ac).2.1
      have hhb_ge : h a ≤ h b := by
        by_cases hbe : b = a
        · rw [hbe]
        · exact ((hmc.2.2.2 b hb_Ac).2.2.2.2 hbe).le
      let θ : ℝ → ℝ := fun t => speed p n g b (flat t + Q r.v) - Φ a * t
      have hθ_d : ∀ t ∈ Icc (h a) (h b), HasDerivAt θ (Φ2 b t - Φ a) t := fun t ht => by
        have ht_dist : |t - h a| < δ₁ := by
          have h1 : |h b - h a| < δ₁ / 2 := by simpa [Real.dist_eq] using hh_c_bd hbd4
          rw [abs_of_nonneg (sub_nonneg.mpr hhb_ge)] at h1
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith only [ht.2, h1, hδ₁]
        have hvt_V : ‖flat t + Q r.v‖ < fc.fb.V₀ := by
          have h1 : ‖flat (h a) + Q r.v‖ < fc.fb.V₀ := by
            rw [show h a = avg r.v from havg_eq.symm]; simpa [Q] using hv_0
          have h2 : ‖flat (h b) + Q r.v‖ < fc.fb.V₀ := by
            have hb_v : ‖flat (h b) + Q r.v‖ < fc.V_c := (hmc.2.2.2 b hb_Ac).1.2.1
            linarith only [hb_v, fc.hV_eq, fc.fb.hV₀_pos]
          by_cases hhe : h b = h a
          · have : t = h a := le_antisymm (ht.2.trans_eq hhe) ht.1; rwa [this]
          · have hpos : 0 < h b - h a := sub_pos.mpr (lt_of_le_of_ne hhb_ge (Ne.symm hhe))
            set s := (t - h a) / (h b - h a)
            have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) hpos.le
            have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith only [ht.2]))
            have hconv : flat t + Q r.v = (1 - s) • (flat (h a) + Q r.v) + s • (flat (h b) + Q r.v) := by
              ext j; simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, flat_apply]
              by_cases hj : j = 0
              · simp only [hj, ↓reduceIte]; dsimp only [s]; field_simp [hpos.ne']; ring
              · simp only [hj, ↓reduceIte, zero_add]; ring
            rw [hconv]
            calc ‖(1 - s) • (flat (h a) + Q r.v) + s • (flat (h b) + Q r.v)‖
                ≤ (1 - s) * ‖flat (h a) + Q r.v‖ + s * ‖flat (h b) + Q r.v‖ := by
                  refine (norm_add_le _ _).trans ?_
                  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs1, abs_of_nonneg hs0]
                  exact le_rfl
              _ < (1 - s) * fc.fb.V₀ + s * fc.fb.V₀ := by
                  by_cases hs_z : s = 0
                  · rw [hs_z]; linarith only [h1]
                  · have hs_p : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_z)
                    nlinarith only [hs1, hs_p, h1, h2]
              _ = fc.fb.V₀ := by ring
        have hdt := (contDiffAt_speed_five_chart fc n hb_0 hvt_V).differentiableAt (by norm_num)
        have hline : HasDerivAt (fun s : ℝ => (b, flat s + Q r.v)) (0, flat 1) t :=
          (hasDerivAt_const t b).prodMk
            ((Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).add_const (Q r.v))
        exact (hdt.hasFDerivAt.comp_hasDerivAt t hline).sub ((hasDerivAt_id t).const_mul (Φ a) |>.congr_deriv (mul_one _))
      have hm := (convex_Icc (h a) (h b)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => (hθ_d t ht).hasDerivWithinAt)
        (fun t ht => by
          rw [Real.norm_eq_abs]
          have htd : dist (b, t) (a, h a) < δ₁ := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            refine max_lt hbd1 ?_
            have h1 : |h b - h a| < δ₁ / 2 := by simpa [Real.dist_eq] using hh_c_bd hbd4
            rw [abs_of_nonneg (sub_nonneg.mpr hhb_ge)] at h1
            rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith only [ht.2, h1, hδ₁]
          have := hφ_bd htd
          change |Φ2 b t - Φ2 a (h a)| < ε_φ at this
          rw [hΦ2_a] at this; exact this.le)
        (left_mem_Icc.mpr hhb_ge) (right_mem_Icc.mpr hhb_ge)
      have hθ_eq : θ (h b) - θ (h a) = -(speed p n g b r.v - Φ a * (h a - h b)) := by
        dsimp only [θ]; rw [hsp_b0, show flat (h a) + Q r.v = r.v by rw [show h a = avg r.v from havg_eq.symm]; simp [Q]]; ring
      rw [hθ_eq, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hhb_ge)] at hm
      have hh_bd : h b - h a ≤ (iteratedDeriv 2 h a / 2 + 1) * (b - a) ^ 2 := by
        have hq := hh_q hb hbd2; rw [Real.dist_eq] at hq
        have hle := (abs_lt.mp hq).2
        have hsqp := sq_pos_of_ne_zero (sub_ne_zero.mpr hb)
        have := (div_lt_iff₀ hsqp).mp (by linarith only [hle] : (h b - h a) / (b - a) ^ 2 < iteratedDeriv 2 h a / 2 + 1)
        exact this.le
      rw [abs_div, abs_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hb))]
      rw [div_lt_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hb))]
      calc |speed p n g b r.v - Φ a * (h a - h b)|
          ≤ ε_φ * (h b - h a) := hm
        _ ≤ ε_φ * ((iteratedDeriv 2 h a / 2 + 1) * (b - a) ^ 2) := mul_le_mul_of_nonneg_left hh_bd hε_φ.le
        _ < ε * (b - a) ^ 2 := by
            have hlt : ε_φ * (iteratedDeriv 2 h a / 2 + 1) < ε := by
              dsimp only [ε_φ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
              nlinarith only [hε, hh2_p]
            rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hlt (sq_pos_of_ne_zero (sub_ne_zero.mpr hb))
    exact (hdiff.add hmul).congr' (by
      filter_upwards [self_mem_nhdsWithin] with b _
      ring) |>.trans_eq (by rw [zero_add])
  have heq_k := tendsto_nhds_unique hratio_s hlim_quot
  change 2 * (iteratedDeriv 2 (fun b => speed p n g b r.v) a / 2) = _
  rw [heq_k, hΦ_a]; ring

end FoldExit.Incoming

