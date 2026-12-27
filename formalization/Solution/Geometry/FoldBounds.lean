module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.Bridge
public import Solution.Geometry.CutoffNemytskii
public import Solution.Geometry.Graph
public import Solution.Geometry.FoldStatic
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Rank-Uniform Derivative Bounds for the Static Fold (Lemma 3.2, Part II)

Proves rank-uniform (independent of `n : ℕ`, including PDE `n = 0`) bounds on
`speed`, `statFluct`, and `statRes` on a small box `|a| < A₀, |b| < V₀, ‖z‖ < Z₀`:
- `FoldBoundsData p`: bundled rank-uniform box and bounds
- `buildFoldBounds ha : FoldBoundsData p`
-/

noncomputable section
open Filter Topology Set
open scoped Classical ContDiff

namespace FoldExit.Geometry

open FoldExit.Spectral FoldExit.PDE

/-! ### 1. Elementary identities for `rawNonlin` and `proj` -/

private lemma avg_proj_eq (n : ℕ) (w : X) : avg (proj n w) = avg w := by
  change (proj n w) 0 = w 0
  rw [proj_apply, ite_eq_left (Nat.eq_zero_or_pos n)]

private lemma invLapQ_proj_flat {p : Model} (hL : 0 < p.L) (n : ℕ) (c : ℝ) :
    invLapQ p hL (proj n (flat c)) = 0 := by
  ext j; simp only [invLapQ_apply, proj_apply, flat_apply, lp.coeFn_zero, Pi.zero_apply]
  by_cases hj : j = 0 <;> simp [hj]

private lemma cutoffNonlin_eq_proj_raw_of_lt {p : Model} {R : ℝ} (hR : 0 < R) (n : ℕ)
    {u v : X} (hu : ‖u‖ < R) :
    cutoffNonlin p R n (u, v) = projCLM n (rawNonlin p u v) := by
  rw [cutoffNonlin, cutoffX_eq_one_of_le hR hu.le, one_smul, projCLM_eq_proj]

private lemma speed_eq_raw_eventually {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (g : Chart) (hg : g.fluct = graphFluct p hL gp n)
    {a : ℝ} (ha : |a| < gp.A_g) {v : X} (hv : ‖v‖ < gp.V_g) :
    speed p n g a =ᶠ[𝓝 v] fun v' => avgCLM (rawNonlin p (graphU p hL gp n a v') v') - avgCLM v' := by
  have hU : ∀ v', g.U a v' = graphU p hL gp n a v' := fun v' => by simp [Chart.U, graphU, hg]
  have hmem : ∀ᶠ v' : X in 𝓝 v, ‖v'‖ < gp.V_g :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds hv)
  filter_upwards [hmem] with v' hv'
  have hvR : ‖v'‖ < gp.R_g := lt_of_lt_of_le hv' gp.hV_le_R
  have hu_le : ‖graphU p hL gp n a v'‖ ≤ gp.R_g :=
    (norm_graphU_lt hL gp n ha hv').le.trans (by linarith [gp.hR_pos])
  have hcut := gp.hcut_eq n (graphU p hL gp n a v') v' hu_le hvR
  rw [speed, hU]
  have h1 : avg (F p n 0 (graphU p hL gp n a v') v') =
      avg (cutoffNonlin p gp.R_g n (graphU p hL gp n a v', v')) - avg (proj n v') := by
    rw [hcut, show avg (F p n 0 _ v' + proj n v') = avg (F p n 0 _ v') + avg (proj n v') from
      map_add avgCLM _ _]; ring
  rw [h1, avg_proj_eq, cutoffNonlin, cutoffX_eq_one_of_le gp.hR_pos hu_le, one_smul, avg_proj_eq]
  rfl

private lemma statRes_eq_raw_eventually {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a : ℝ} {v : X} (hv : ‖v‖ < gp.R_g)
    (hu : ‖flat a + statFluct p hL gp n a v‖ < gp.R_g) :
    (fun q : ℝ × X => statRes p hL gp n q.1 q.2) =ᶠ[𝓝 (a, v)]
      fun q : ℝ × X => avgCLM (rawNonlin p (flat q.1 + statFluct p hL gp n q.1 q.2) q.2) - avgCLM q.2 := by
  have hst_c : ContinuousAt (fun q : ℝ × X => flat q.1 + statFluct p hL gp n q.1 q.2) (a, v) :=
    (flatCLM.continuous.continuousAt.comp continuous_fst.continuousAt).add
      (contDiffAt_statFluct_five hL gp n a hv).continuousAt
  have h1 : ∀ᶠ q : ℝ × X in 𝓝 (a, v), ‖q.2‖ < gp.R_g :=
    (continuous_norm.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hv)
  have h2 : ∀ᶠ q : ℝ × X in 𝓝 (a, v), ‖flat q.1 + statFluct p hL gp n q.1 q.2‖ < gp.R_g :=
    (continuous_norm.continuousAt.comp hst_c).eventually (gt_mem_nhds hu)
  filter_upwards [h1, h2] with q hq1 hq2
  have hcut := gp.hcut_eq n (flat q.1 + statFluct p hL gp n q.1 q.2) q.2 hq2.le hq1
  rw [statRes]
  have ha1 : avg (F p n 0 (flat q.1 + statFluct p hL gp n q.1 q.2) q.2) =
      avg (cutoffNonlin p gp.R_g n (flat q.1 + statFluct p hL gp n q.1 q.2, q.2)) - avg (proj n q.2) := by
    rw [hcut, show avg (F p n 0 _ q.2 + proj n q.2) = avg (F p n 0 _ q.2) + avg (proj n q.2) from
      map_add avgCLM _ _]; ring
  rw [ha1, avg_proj_eq, cutoffNonlin, cutoffX_eq_one_of_le gp.hR_pos hq2.le, one_smul, avg_proj_eq]
  rfl

private lemma avg_rawNonlin_flat {p : Model} (hL : 0 < p.L) {R_max : ℝ}
    (hsafe : ∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max → safe p 0 u v)
    {a b : ℝ} (ha : |a| < 3 * R_max) (hb : |b| < 3 * R_max) :
    avgCLM (rawNonlin p (flat a) (flat b)) - b = p.f (a, b, 0) := by
  have hs := hsafe (flat a) (flat b) (by rwa [norm_flat]) (by rwa [norm_flat])
  rw [rawNonlin_eq_F0_add hL fun x hx => (hs.1 x hx)]
  have ha_eq : avgCLM (F p 0 0 (flat a) (flat b) + flat b) = avg (F p 0 0 (flat a) (flat b)) + b := by
    rw [map_add]; change avg (F p 0 0 _ _) + flat b 0 = _; simp [flat_apply]
  rw [ha_eq, show avg (F p 0 0 (flat a) (flat b)) + b - b = avg (F p 0 0 (flat a) (flat b)) by ring]
  change (proj 0 (bundle (pointwise p p.f 0 (flat a) (flat b)))) 0 = p.f (a, b, 0)
  rw [proj_apply, ite_eq_left (Or.inl rfl), bundle_apply_of_mem hs.2.1 0]
  unfold pointwise analysis; simp_rw [value_flat]
  have hm0 : ∀ x, mode p 0 x = 1 := fun x => by simp [mode]
  simp_rw [hm0, mul_one, q_zero, Real.sqrt_one, one_mul, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hL.ne']; ring

private lemma rawNonlin_d11_zero {p : Model} (ha : admissible p) {R_max : ℝ} (hR : 0 < R_max)
    (hsafe : ∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max → safe p 0 u v)
    (hraw_sm : ScaleSmoothOn 5 (Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max))
      (fun z : X × X => rawNonlin p z.1 z.2)) :
    let R : X × X → X := fun z => rawNonlin p z.1 z.2
    avgCLM (fderiv ℝ (fderiv ℝ R) (0, 0) (flat 1, 0) (flat 1, 0)) = 2 := by
  intro R
  have hS : IsOpen (Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max)) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have h0m : ((0 : X), (0 : X)) ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max) :=
    ⟨Metric.mem_ball_self (by positivity), Metric.mem_ball_self (by positivity)⟩
  have hlin : (fun a : ℝ => avgCLM (R (flatCLM a, 0))) =ᶠ[𝓝 (0 : ℝ)] fun a : ℝ => p.f (a, 0, 0) := by
    have hmem : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), |a| < 3 * R_max :=
      continuous_abs.continuousAt.eventually (by
        change ∀ᶠ y in 𝓝 (|(0 : ℝ)|), y < 3 * R_max; rw [abs_zero]; exact gt_mem_nhds (by positivity))
    filter_upwards [hmem] with a ha'
    have h := avg_rawNonlin_flat ha.1 hsafe ha' (b := 0) (by rw [abs_zero]; positivity)
    simpa [flatCLM_apply, flat_zero] using h
  have hd1 : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ),
      deriv (fun b : ℝ => avgCLM (R (flatCLM b, 0))) a =
      avgCLM (fderiv ℝ R (flatCLM a, 0) (flat 1, 0)) := by
    have hmem : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ),
        (flatCLM a, (0 : X)) ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max) :=
      ((flatCLM.continuous.continuousAt).prodMk continuousAt_const).eventually (by
        change ∀ᶠ w in 𝓝 (flatCLM 0, (0 : X)),
          w ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max)
        rw [show (flatCLM 0, (0 : X)) = (0, 0) by simp]
        exact hS.mem_nhds h0m)
    filter_upwards [hmem] with a hm
    have hRd := (hraw_sm.contDiffOn_one.differentiableOn one_ne_zero _ hm).differentiableAt (hS.mem_nhds hm)
    have hline : HasDerivAt (fun b : ℝ => (flatCLM b, (0 : X))) (flat 1, (0 : X)) a :=
      (flatCLM.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_id a)).prodMk (hasDerivAt_const a 0)
    exact ((avgCLM.hasFDerivAt.comp _ hRd.hasFDerivAt).comp_hasDerivAt a hline).deriv
  have hd2 : HasDerivAt (fun a : ℝ => avgCLM (fderiv ℝ R (flatCLM a, 0) (flat 1, 0)))
      (avgCLM (fderiv ℝ (fderiv ℝ R) (0, 0) (flat 1, 0) (flat 1, 0))) 0 := by
    have hDRd : DifferentiableAt ℝ (fderiv ℝ R) (0, 0) :=
      (hraw_sm.2.2.2.2.contDiffOn_one.differentiableOn one_ne_zero _ h0m).differentiableAt (hS.mem_nhds h0m)
    have hline : HasDerivAt (fun b : ℝ => (flatCLM b, (0 : X))) (flat 1, (0 : X)) 0 :=
      (flatCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).prodMk (hasDerivAt_const 0 0)
    have h0eq : (flatCLM 0, (0 : X)) = ((0 : X), (0 : X)) := by simp
    have hDRd' : HasFDerivAt (fderiv ℝ R) (fderiv ℝ (fderiv ℝ R) (0, 0)) (flatCLM 0, (0 : X)) :=
      h0eq ▸ hDRd.hasFDerivAt
    have hDR_line : HasDerivAt (fun b : ℝ => fderiv ℝ R (flatCLM b, (0 : X)))
        (fderiv ℝ (fderiv ℝ R) (0, 0) (flat 1, (0 : X))) 0 :=
      hDRd'.comp_hasDerivAt 0 hline
    have hcomp : HasDerivAt (fun b : ℝ => fderiv ℝ R (flatCLM b, (0 : X)) (flat 1, (0 : X)))
        (fderiv ℝ (fderiv ℝ R) (0, 0) (flat 1, (0 : X)) (flat 1, (0 : X))) 0 :=
      (ContinuousLinearMap.apply ℝ X (flat 1, (0 : X))).hasFDerivAt.comp_hasDerivAt 0 hDR_line
    exact avgCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hid2 : iteratedDeriv 2 (fun a : ℝ => avgCLM (R (flatCLM a, 0))) 0 =
      avgCLM (fderiv ℝ (fderiv ℝ R) (0, 0) (flat 1, 0) (flat 1, 0)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hd2.congr_of_eventuallyEq hd1).deriv
  rw [← hid2, hlin.iteratedDeriv_eq 2, d11_f_eq_two ha]

/-! ### 2. Directional 1st and 2nd derivative bounds along `(a + t da, flat (b + t db) + z)` -/

private lemma line_statFluct_bounds {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {R_max M₁ M₂ : ℝ} (_hR_max : 0 < R_max) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hraw_sm : ScaleSmoothOn 5 (Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max))
      (fun z : X × X => rawNonlin p z.1 z.2))
    (hD_lin : ∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max →
      ‖fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (u, v)‖ ≤ M₁ * max ‖u‖ ‖v‖)
    (hD2_bd : ∀ z ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max),
      ‖fderiv ℝ (fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2)) z‖ ≤ M₂)
    {a b da db : ℝ} {z : X} (hz0 : avg z = 0)
    (hv_lt : ‖flat b + z‖ < min gp.R_g (3 * R_max))
    (hu_lt : ‖flat a + statFluct p hL gp n a (flat b + z)‖ < min gp.R_g (3 * R_max))
    (hsmall : (μ p 1)⁻¹ * (M₁ * max ‖flat a + statFluct p hL gp n a (flat b + z)‖ ‖flat b + z‖) ≤ 1 / 2) :
    let v₀ := flat b + z
    let u₀ := flat a + statFluct p hL gp n a v₀
    let R : X × X → X := fun w => rawNonlin p w.1 w.2
    let γ : ℝ → ℝ × X := fun t => (a + t * da, flat (b + t * db) + z)
    let y : ℝ → X := fun t => statFluct p hL gp n (γ t).1 (γ t).2
    let r : ℝ → ℝ := fun t => statRes p hL gp n (γ t).1 (γ t).2
    let _K_n : X →L[ℝ] X := (invLapQ p hL).comp (QCLM.comp (projCLM n))
    ‖deriv y 0‖ ≤ 2 * (μ p 1)⁻¹ * (M₁ * max ‖u₀‖ ‖v₀‖) * max |da| |db| ∧
    ‖iteratedDeriv 2 y 0‖ ≤ 2 * (μ p 1)⁻¹ * M₂ * (max |da| |db| + ‖deriv y 0‖) ^ 2 ∧
    deriv r 0 = avgCLM (fderiv ℝ R (u₀, v₀) (flat da + deriv y 0, flat db)) - db ∧
    iteratedDeriv 2 r 0 = avgCLM (fderiv ℝ (fderiv ℝ R) (u₀, v₀)
      (flat da + deriv y 0, flat db) (flat da + deriv y 0, flat db) +
      fderiv ℝ R (u₀, v₀) (iteratedDeriv 2 y 0, 0)) := by
  intro v₀ u₀ R γ y r K_n
  let u : ℝ → X := fun t => flat (γ t).1 + y t
  have hS : IsOpen (Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max)) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hv_Rg : ‖v₀‖ < gp.R_g := lt_of_lt_of_le hv_lt (min_le_left _ _)
  have hu_Rg : ‖u₀‖ < gp.R_g := lt_of_lt_of_le hu_lt (min_le_left _ _)
  have huv_mem : (u₀, v₀) ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max) :=
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le hu_lt (min_le_right _ _),
     by simpa [Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le hv_lt (min_le_right _ _)⟩
  have hγ0 : γ 0 = (a, v₀) := by simp [γ, v₀]
  have hγ_cd : ContDiffAt ℝ 5 γ 0 :=
    (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)).prodMk
      (((flatCLM.contDiff.contDiffAt.of_le le_top).comp 0
        (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const))).add contDiffAt_const)
  have hy_cd : ContDiffAt ℝ 5 y 0 :=
    (hγ0 ▸ contDiffAt_statFluct_five hL gp n a hv_Rg).comp 0 hγ_cd
  have hu_d : ∀ t : ℝ, DifferentiableAt ℝ y t → HasDerivAt u (flat da + deriv y t) t := fun t ht =>
    (flatCLM.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).mul_const da).const_add a |>.congr_deriv (one_mul da))).add ht.hasDerivAt
  have hv_d : ∀ t : ℝ, HasDerivAt (fun s => (γ s).2) (flat db) t := fun t =>
    (flatCLM.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).mul_const db).const_add b |>.congr_deriv (one_mul db))).add_const z
  have hKn_le : ‖K_n‖ ≤ (μ p 1)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (mu_pos hL one_pos).le) fun w => by
      change ‖invLapQ p hL (QCLM (projCLM n w))‖ ≤ _
      rw [QCLM_eq_Q, projCLM_eq_proj]
      exact ((invLapQ p hL).le_opNorm _).trans
        (mul_le_mul (norm_invLapQ_le hL) ((norm_Q_le _).trans (norm_proj_le n w))
          (norm_nonneg _) (inv_nonneg.mpr (mu_pos hL one_pos).le))
  have hy_eq_ev : y =ᶠ[𝓝 (0 : ℝ)] fun t => -invLapQ p hL (proj n z) + K_n (R (u t, (γ t).2)) := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ‖(γ t).2‖ < gp.R_g :=
      (continuous_norm.continuousAt.comp hγ_cd.continuousAt.snd).eventually
        (by change ∀ᶠ w in 𝓝 ‖(γ 0).2‖, w < gp.R_g; rw [hγ0]; exact gt_mem_nhds hv_Rg)
    have h2 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ‖u t‖ < gp.R_g :=
      (continuous_norm.continuousAt.comp ((flatCLM.continuous.continuousAt.comp hγ_cd.continuousAt.fst).add hy_cd.continuousAt)).eventually
        (by change ∀ᶠ w in 𝓝 ‖u 0‖, w < gp.R_g; rw [show u 0 = u₀ by simp [u, y, hγ0, u₀]]; exact gt_mem_nhds hu_Rg)
    filter_upwards [h1, h2] with t ht1 ht2
    have hst := statFluct_eq hL gp n (γ t).1 ht1
    have hlin : invLapQ p hL (proj n (γ t).2) = invLapQ p hL (proj n z) := by
      dsimp only [γ]
      rw [← projCLM_eq_proj n, map_add, projCLM_eq_proj, projCLM_eq_proj, map_add,
        invLapQ_proj_flat hL n, zero_add]
    rw [hlin, cutoffNonlin_eq_proj_raw_of_lt gp.hR_pos n ht2] at hst
    change y t = -invLapQ p hL (proj n z) + invLapQ p hL (QCLM (projCLM n (R (u t, (γ t).2))))
    rwa [QCLM_eq_Q]
  have huv_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      (u t, (γ t).2) ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max) :=
    (((flatCLM.continuous.continuousAt.comp hγ_cd.continuousAt.fst).add hy_cd.continuousAt).prodMk
      hγ_cd.continuousAt.snd).eventually (by
        change ∀ᶠ w in 𝓝 (u 0, (γ 0).2), w ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max)
        rw [show (u 0, (γ 0).2) = (u₀, v₀) by simp [u, y, hγ0, u₀, v₀]]
        exact hS.mem_nhds huv_mem)
  have hy_ev_diff : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ y t :=
    (hy_cd.eventually (by norm_num)).mono fun t ht => ht.differentiableAt (by norm_num)
  have hy_d1_ev : deriv y =ᶠ[𝓝 (0 : ℝ)] fun t => K_n (fderiv ℝ R (u t, (γ t).2) (flat da + deriv y t, flat db)) := by
    filter_upwards [hy_eq_ev.eventually_nhds, huv_ev, hy_ev_diff] with t hteq htmem htd
    have hRd := (hraw_sm.contDiffOn_one.differentiableOn one_ne_zero _ htmem).differentiableAt (hS.mem_nhds htmem)
    have hpair_d : HasDerivAt (fun s => (u s, (γ s).2)) (flat da + deriv y t, flat db) t :=
      (hu_d t htd).prodMk (hv_d t)
    have hrhs := (hasDerivAt_const t (-invLapQ p hL (proj n z))).add
      ((K_n.hasFDerivAt.comp _ hRd.hasFDerivAt).comp_hasDerivAt t hpair_d)
    exact ((hrhs.congr_deriv (zero_add _)).congr_of_eventuallyEq hteq).deriv
  have hy1_val : deriv y 0 = K_n (fderiv ℝ R (u₀, v₀) (flat da + deriv y 0, flat db)) := by
    have h := hy_d1_ev.self_of_nhds
    simpa [u, y, hγ0, u₀, v₀] using h
  set m_D := M₁ * max ‖u₀‖ ‖v₀‖
  have hDR0 : ‖fderiv ℝ R (u₀, v₀)‖ ≤ m_D :=
    hD_lin u₀ v₀ (lt_of_lt_of_le hu_lt (min_le_right _ _)) (lt_of_lt_of_le hv_lt (min_le_right _ _))
  have hvn_d : ‖(flat da + deriv y 0, flat db)‖ ≤ max |da| |db| + ‖deriv y 0‖ := by
    have hsp : (flat da + deriv y 0, flat db) = (flat da, flat db) + (deriv y 0, 0) := by ext <;> simp
    rw [hsp]; refine (norm_add_le _ _).trans ?_
    rw [Prod.norm_def, Prod.norm_def, norm_flat, norm_flat, norm_zero, max_eq_left (norm_nonneg _)]
  have hy1_bd : ‖deriv y 0‖ ≤ 2 * (μ p 1)⁻¹ * m_D * max |da| |db| := by
    have h2 : ‖deriv y 0‖ ≤ (μ p 1)⁻¹ * (m_D * (max |da| |db| + ‖deriv y 0‖)) := by
      conv_lhs => rw [hy1_val]
      exact (K_n.le_opNorm _).trans (mul_le_mul hKn_le
        (((fderiv ℝ R (u₀, v₀)).le_opNorm _).trans (mul_le_mul hDR0 hvn_d (norm_nonneg _) (by positivity)))
        (norm_nonneg _) (inv_nonneg.mpr (mu_pos hL one_pos).le))
    have hhalf : (μ p 1)⁻¹ * m_D * ‖deriv y 0‖ ≤ (1 / 2) * ‖deriv y 0‖ :=
      mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
    linarith
  have hy1_d : HasDerivAt (deriv y) (iteratedDeriv 2 y 0) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hcd1 : ContDiffAt ℝ 4 (fun t => fderiv ℝ y t 1) 0 :=
      (hy_cd.fderiv_right (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).clm_apply contDiffAt_const
    exact (hcd1.differentiableAt (by norm_num)).hasDerivAt
  have hDRd : DifferentiableAt ℝ (fderiv ℝ R) (u₀, v₀) :=
    (hraw_sm.2.2.2.2.contDiffOn_one.differentiableOn one_ne_zero _ huv_mem).differentiableAt (hS.mem_nhds huv_mem)
  have hpair_d0 : HasDerivAt (fun s => (u s, (γ s).2)) (flat da + deriv y 0, flat db) 0 :=
    (hu_d 0 (hy_cd.differentiableAt (by norm_num))).prodMk (hv_d 0)
  have hvec_d : HasDerivAt (fun t => (flat da + deriv y t, flat db)) (iteratedDeriv 2 y 0, 0) 0 :=
    (hy1_d.const_add (flat da)).prodMk (hasDerivAt_const 0 (flat db))
  have hDR_line : HasDerivAt (fun t => fderiv ℝ R (u t, (γ t).2))
      (fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat da + deriv y 0, flat db)) 0 := by
    have hp0 : (u 0, (γ 0).2) = (u₀, v₀) := by simp [u, y, hγ0, u₀, v₀]
    exact (hp0 ▸ hDRd.hasFDerivAt : HasFDerivAt (fderiv ℝ R) _ _).comp_hasDerivAt 0 hpair_d0
  have hclm := (hDR_line.clm_apply hvec_d).congr_deriv (by
    rw [show (u 0, (γ 0).2) = (u₀, v₀) by simp [u, y, hγ0, u₀, v₀]])
  have hy2_val : iteratedDeriv 2 y 0 = K_n (fderiv ℝ (fderiv ℝ R) (u₀, v₀)
      (flat da + deriv y 0, flat db) (flat da + deriv y 0, flat db) +
      fderiv ℝ R (u₀, v₀) (iteratedDeriv 2 y 0, 0)) := by
    have hK := (K_n.hasFDerivAt.comp_hasDerivAt 0 hclm).congr_of_eventuallyEq hy_d1_ev
    conv_lhs => rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hK.deriv
  have hy2_bd : ‖iteratedDeriv 2 y 0‖ ≤ 2 * (μ p 1)⁻¹ * M₂ * (max |da| |db| + ‖deriv y 0‖) ^ 2 := by
    have hD2 : ‖fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat da + deriv y 0, flat db) (flat da + deriv y 0, flat db)‖ ≤
        M₂ * (max |da| |db| + ‖deriv y 0‖) ^ 2 :=
      (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hD2_bd _ huv_mem) hvn_d (norm_nonneg _) hM₂))
        hvn_d (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hD1 : ‖fderiv ℝ R (u₀, v₀) (iteratedDeriv 2 y 0, 0)‖ ≤ m_D * ‖iteratedDeriv 2 y 0‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right hDR0 (norm_nonneg _)
    have htot : ‖iteratedDeriv 2 y 0‖ ≤ (μ p 1)⁻¹ * (M₂ * (max |da| |db| + ‖deriv y 0‖) ^ 2 + m_D * ‖iteratedDeriv 2 y 0‖) := by
      conv_lhs => rw [hy2_val]
      refine (K_n.le_opNorm _).trans (mul_le_mul hKn_le ?_ (norm_nonneg _) (inv_nonneg.mpr (mu_pos hL one_pos).le))
      exact (norm_add_le _ _).trans (add_le_add hD2 hD1)
    have hhalf : (μ p 1)⁻¹ * m_D * ‖iteratedDeriv 2 y 0‖ ≤ (1 / 2) * ‖iteratedDeriv 2 y 0‖ :=
      mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
    linarith
  have hr_eq_ev : r =ᶠ[𝓝 (0 : ℝ)] fun t => avgCLM (R (u t, (γ t).2)) - (b + t * db) := by
    have hraw_ev := statRes_eq_raw_eventually hL gp n hv_Rg hu_Rg
    have hcomp := hγ_cd.continuousAt.eventually (by rwa [hγ0])
    filter_upwards [hcomp] with t ht
    have havg_v : avgCLM (γ t).2 = b + t * db := by
      dsimp only [γ]; rw [map_add]; change flat (b + t * db) 0 + z 0 = b + t * db
      rw [flat_apply, ite_eq_left rfl, show z 0 = 0 from hz0, add_zero]
    rwa [havg_v] at ht
  have hr_d1_ev : deriv r =ᶠ[𝓝 (0 : ℝ)] fun t =>
      avgCLM (fderiv ℝ R (u t, (γ t).2) (flat da + deriv y t, flat db)) - db := by
    filter_upwards [hr_eq_ev.eventually_nhds, huv_ev, hy_ev_diff] with t hteq htmem htd
    have hRd := (hraw_sm.contDiffOn_one.differentiableOn one_ne_zero _ htmem).differentiableAt (hS.mem_nhds htmem)
    have hpair_d : HasDerivAt (fun s => (u s, (γ s).2)) (flat da + deriv y t, flat db) t :=
      (hu_d t htd).prodMk (hv_d t)
    have hlin_d : HasDerivAt (fun s : ℝ => b + s * db) db t := by
      simpa using ((hasDerivAt_id t).mul_const db).const_add b
    have hrhs := ((avgCLM.hasFDerivAt.comp _ hRd.hasFDerivAt).comp_hasDerivAt t hpair_d).sub hlin_d
    exact (hrhs.congr_of_eventuallyEq hteq).deriv
  have hr1_val : deriv r 0 = avgCLM (fderiv ℝ R (u₀, v₀) (flat da + deriv y 0, flat db)) - db := by
    simpa [u, y, hγ0, u₀, v₀] using hr_d1_ev.self_of_nhds
  have hr2_val : iteratedDeriv 2 r 0 = avgCLM (fderiv ℝ (fderiv ℝ R) (u₀, v₀)
      (flat da + deriv y 0, flat db) (flat da + deriv y 0, flat db) +
      fderiv ℝ R (u₀, v₀) (iteratedDeriv 2 y 0, 0)) := by
    have havg := ((avgCLM.hasFDerivAt.comp_hasDerivAt 0 hclm).sub_const db).congr_of_eventuallyEq hr_d1_ev
    conv_lhs => rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact havg.deriv
  exact ⟨hy1_bd, hy2_bd, hr1_val, hr2_val⟩

/-! ### 3. Context structure & modular helper lemmas -/

private lemma fderiv_comp_inl_norm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] F) (R : E × E → F) (g : E → F) (u v : E) (c : F)
    (hRd : DifferentiableAt ℝ R (u, v))
    (hev : g =ᶠ[𝓝 u] fun u' => L (R (u', v)) - c)
    (hL : ∀ w, ‖L w‖ ≤ ‖w‖) {M : ℝ} (hDR : ‖fderiv ℝ R (u, v)‖ ≤ M) (hM : 0 ≤ M) :
    ‖fderiv ℝ g u‖ ≤ M := by
  have hpair : HasFDerivAt (fun u' : E => (u', v)) ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)) u :=
    (hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) v u)
  have h1 := (L.hasFDerivAt.comp u (hRd.hasFDerivAt.comp u hpair)).sub_const c
  have h2 := h1.congr_of_eventuallyEq hev
  rw [h2.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun h => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  refine (hL _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right hDR (norm_nonneg h)

private lemma fderiv_speed_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (avgL : E →L[ℝ] ℝ) (R : E × E → E) (U : ℝ × E → E) (sp : E → ℝ) (a : ℝ) (v h : E)
    (hRd : DifferentiableAt ℝ R (U (a, v), v))
    (hUd : DifferentiableAt ℝ U (a, v))
    (hev : sp =ᶠ[𝓝 v] fun v' => avgL (R (U (a, v'), v')) - avgL v') :
    fderiv ℝ sp v h = avgL (fderiv ℝ R (U (a, v), v) (fderiv ℝ U (a, v) (0, h), h)) - avgL h := by
  have hpairU : HasFDerivAt (fun v' : E => (a, v')) ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) v :=
    (hasFDerivAt_const (𝕜 := ℝ) a v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v)
  have hU : HasFDerivAt (fun v' : E => U (a, v'))
      ((fderiv ℝ U (a, v)).comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) v :=
    hUd.hasFDerivAt.comp v hpairU
  have hR : HasFDerivAt (fun v' : E => R (U (a, v'), v'))
      ((fderiv ℝ R (U (a, v), v)).comp
        (((fderiv ℝ U (a, v)).comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))).prod
          (ContinuousLinearMap.id ℝ E))) v :=
    HasFDerivAt.comp (g := R) v hRd.hasFDerivAt (hU.prodMk (hasFDerivAt_id (𝕜 := ℝ) v))
  have h1 := (avgL.hasFDerivAt.comp v hR).sub avgL.hasFDerivAt
  have h2 := h1.congr_of_eventuallyEq hev
  have hEq := congrArg (fun T : E →L[ℝ] ℝ => T h) h2.fderiv
  simpa only [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply] using hEq

private lemma fderiv_snd_bound_of_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : ℝ × E → E) (a : ℝ) (v c : E) {L : ℝ} (_hL : 0 ≤ L)
    (hUd : DifferentiableAt ℝ U (a, v))
    (hlip : ∀ᶠ v' in 𝓝 v, ‖(U (a, v') - c) - (U (a, v) - c)‖ ≤ L * ‖v' - v‖) :
    ∀ h : E, ‖fderiv ℝ U (a, v) (0, h)‖ ≤ L * ‖h‖ := by
  intro h
  have hpairU : HasFDerivAt (fun v' : E => (a, v')) ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) v :=
    (hasFDerivAt_const (𝕜 := ℝ) a v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v)
  have hfl := (hUd.hasFDerivAt.comp v hpairU).sub_const c
  set T : E →L[ℝ] E := (fderiv ℝ U (a, v)).comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))
  have hval : T h = fderiv ℝ U (a, v) (0, h) := by
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply]
  rw [← hval]
  by_cases hh : h = 0
  · simp [hh]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlo := Asymptotics.isLittleO_iff.mp hfl.isLittleO (c := ε / ‖h‖) (div_pos hε (norm_pos_iff.mpr hh))
  have htend : Tendsto (fun t : ℝ => v + t • h) (𝓝[>] 0) (𝓝 v) := by
    have hc : Continuous (fun t : ℝ => v + t • h) := continuous_const.add (continuous_id.smul continuous_const)
    have ht : Tendsto (fun t : ℝ => v + t • h) (𝓝[>] 0) (𝓝 (v + (0 : ℝ) • h)) :=
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [show v + (0 : ℝ) • h = v by simp] at ht
  obtain ⟨t, ⟨ht_lo, ht_lip⟩, ht_pos⟩ :=
    (((htend.eventually hlo).and (htend.eventually hlip)).and self_mem_nhdsWithin).exists
  have hsm : ‖v + t • h - v‖ = t * ‖h‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
  rw [hsm, add_sub_cancel_left, map_smul,
    show ε / ‖h‖ * (t * ‖h‖) = ε * t by field_simp [(norm_pos_iff.mpr hh).ne']] at ht_lo
  rw [hsm] at ht_lip
  have htri : t * ‖T h‖ ≤
      ‖(U (a, v + t • h) - c) - (U (a, v) - c) - t • T h‖ +
      ‖(U (a, v + t • h) - c) - (U (a, v) - c)‖ := by
    calc _ = ‖t • T h‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ = ‖((U (a, v + t • h) - c) - (U (a, v) - c)) -
            ((U (a, v + t • h) - c) - (U (a, v) - c) - t • T h)‖ := by congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans_eq (add_comm _ _)
  dsimp only [Function.comp_apply] at ht_lo
  exact le_of_mul_le_mul_left (by nlinarith) ht_pos

private lemma norm_fderiv_sub_apply2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D₁ D₂ : E →L[ℝ] E →L[ℝ] F) (v : E) {M : ℝ} (hD : ‖D₁ - D₂‖ ≤ M) (hv : ‖v‖ = 1) :
    ‖D₁ v v - D₂ v v‖ ≤ M := by
  have hsub : D₁ v v - D₂ v v = (D₁ - D₂) v v := rfl
  rw [hsub]
  calc ‖(D₁ - D₂) v v‖ ≤ ‖(D₁ - D₂) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖D₁ - D₂‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
    _ ≤ M := by rw [hv, mul_one, mul_one]; exact hD

structure RawFoldCtx (p : Model) where
  ha : admissible p
  gp : GraphParams p
  R_max : ℝ
  M₁ : ℝ
  M₂ : ℝ
  M₃ : ℝ
  C_sob : ℝ
  δ_d1 : ℝ
  hR_max : 0 < R_max
  hM₁ : 0 ≤ M₁
  hM₂ : 0 ≤ M₂
  hM₃ : 0 ≤ M₃
  hC_sob : 0 < C_sob
  hδ_d1 : 0 < δ_d1
  hsob : ∀ u : X, ∀ x : ℝ, |value p u x| ≤ C_sob * ‖u‖
  hd1_near : ∀ x : ℝ × ℝ × ℝ, ‖x‖ < δ_d1 → |fderiv ℝ p.f x (1, 0, 0)| ≤ μ p 1 / 16
  hsafe : ∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max → safe p 0 u v
  hraw_sm : ScaleSmoothOn 5 (Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max))
    (fun z : X × X => rawNonlin p z.1 z.2)
  hD_lin : ∀ u v : X, ‖u‖ < 3 * R_max → ‖v‖ < 3 * R_max →
    ‖fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2) (u, v)‖ ≤ M₁ * max ‖u‖ ‖v‖
  hD2_bd : ∀ z ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max),
    ‖fderiv ℝ (fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2)) z‖ ≤ M₂
  hD2_lip : ∀ z ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max),
    ‖fderiv ℝ (fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2)) z -
      fderiv ℝ (fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2)) (0, 0)‖ ≤ M₃ * ‖z‖
  hd11_0 : avgCLM (fderiv ℝ (fderiv ℝ (fun z : X × X => rawNonlin p z.1 z.2)) (0, 0) (flat 1, 0) (flat 1, 0)) = 2
  R_u : ℝ
  C_st : ℝ
  C_u : ℝ
  C_2 : ℝ
  C_z : ℝ
  C_a0 : ℝ
  K_small : ℝ
  V₀ : ℝ
  A₀ : ℝ
  Z₀ : ℝ
  hR_u_eq : R_u = min gp.R_g (3 * R_max)
  hC_st_eq : C_st = 2 * (μ p 1)⁻¹ * (1 + gp.C₁ * gp.R_g)
  hC_u_eq : C_u = 2 * C_st + 2 * gp.C_v + 4
  hC_2_eq : C_2 = M₂ * 4 + M₁ * (2 * (μ p 1)⁻¹ * M₂ * 4) + 1
  hC_z_eq : C_z = M₁ * (3 * R_max) * (1 + C_st) + 1
  hC_a0_eq : C_a0 = 2 * M₁ * (1 + C_st) + 1
  hK_ge : max (32 * C_2 * (2 * M₁ * C_u + 1))
    (max (32 * (μ p 1)⁻¹ * M₁ * C_u + 2 * C_u * (gp.C_v + 1) * (M₁ + 1) + 1)
      (M₂ * 16 * (2 * (μ p 1)⁻¹ * M₁ * C_u) + M₁ * C_u * (2 * (μ p 1)⁻¹ * M₂ * 4) + M₃ * C_u * 2 + 1)) ≤ K_small
  hV₀_pos : 0 < V₀
  hA₀_pos : 0 < A₀
  hZ₀_pos : 0 < Z₀
  hV_le_Vg : V₀ ≤ gp.V_g / 2
  hV_le_Ru : V₀ ≤ R_u / (4 * C_u)
  hV_le_K : V₀ ≤ 1 / (16 * K_small)
  hV_le_d1 : V₀ ≤ δ_d1 / (2 * C_u * C_sob + 1)
  hA_le_Ag : A₀ ≤ gp.A_g
  hA_le_V : A₀ ≤ V₀ / 2
  hA_le_sm : A₀ ≤ V₀ / (16 * (M₁ * C_u * 2 * V₀ + 1))
  hZ_le_V : Z₀ ≤ V₀ / 4
  hZ_le_Cz : Z₀ ≤ V₀ / (16 * C_z)

namespace RawFoldCtx

variable {p : Model} (c : RawFoldCtx p)

private lemma hL (c : RawFoldCtx p) : 0 < p.L := c.ha.1
private lemma hS (c : RawFoldCtx p) : IsOpen (Metric.ball (0 : X) (3 * c.R_max) ×ˢ Metric.ball (0 : X) (3 * c.R_max)) :=
  Metric.isOpen_ball.prod Metric.isOpen_ball
private lemma hμ1 (c : RawFoldCtx p) : 0 < μ p 1 := mu_pos c.hL one_pos
private lemma hC_st : 0 ≤ c.C_st := by
  rw [c.hC_st_eq]; have := c.hμ1; have := c.gp.hC₁_pos; have := c.gp.hR_pos; positivity
private lemma hC_u_ge : 2 ≤ c.C_u := by rw [c.hC_u_eq]; linarith [c.gp.hC_v_pos, c.hC_st]
private lemma hC_u_pos : 0 < c.C_u := by linarith [c.hC_u_ge]
private lemma hC_2_ge : 1 ≤ c.C_2 := by
  rw [c.hC_2_eq]; exact le_add_of_nonneg_left (by have := c.hμ1; have := c.hM₁; have := c.hM₂; positivity)
private lemma hC_z_pos : 0 < c.C_z := by
  rw [c.hC_z_eq]; have := c.hM₁; have := c.hR_max; have := c.hC_st; positivity
private lemma hC_a0_pos : 0 < c.C_a0 := by
  rw [c.hC_a0_eq]; have := c.hM₁; have := c.hC_st; positivity
private lemma hK1 : 32 * c.C_2 * (2 * c.M₁ * c.C_u + 1) ≤ c.K_small :=
  (le_max_left _ _).trans c.hK_ge
private lemma hK2 : 32 * (μ p 1)⁻¹ * c.M₁ * c.C_u + 2 * c.C_u * (c.gp.C_v + 1) * (c.M₁ + 1) + 1 ≤ c.K_small :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans c.hK_ge
private lemma hK3 : c.M₂ * 16 * (2 * (μ p 1)⁻¹ * c.M₁ * c.C_u) +
    c.M₁ * c.C_u * (2 * (μ p 1)⁻¹ * c.M₂ * 4) + c.M₃ * c.C_u * 2 + 1 ≤ c.K_small :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans c.hK_ge
private lemma hK_pos : 0 < c.K_small := by
  have h1 : 0 ≤ 32 * (μ p 1)⁻¹ * c.M₁ * c.C_u := by have := c.hμ1; have := c.hM₁; have := c.hC_u_pos; positivity
  have h2 : 0 ≤ 2 * c.C_u * (c.gp.C_v + 1) * (c.M₁ + 1) := by have := c.hC_u_pos; have := c.gp.hC_v_pos; have := c.hM₁; positivity
  linarith [c.hK2]
private lemma hsmall_V : c.K_small * c.V₀ ≤ 1 / 16 := by
  have hpos : 0 < 16 * c.K_small := mul_pos (by norm_num) c.hK_pos
  have := (le_div_iff₀ hpos).mp c.hV_le_K; linarith
private lemma hCuV_lt_Ru : 4 * c.C_u * c.V₀ ≤ c.R_u := by
  have hpos : 0 < 4 * c.C_u := mul_pos (by norm_num) c.hC_u_pos
  have := (le_div_iff₀ hpos).mp c.hV_le_Ru; linarith

private lemma hv_norm {b : ℝ} {z : X} (hb : |b| < c.V₀) (hz : ‖z‖ < c.Z₀) :
    ‖flat b + z‖ < 3 * c.V₀ / 2 := by
  have hz' : ‖z‖ < c.V₀ / 4 := lt_of_lt_of_le hz c.hZ_le_V
  calc ‖flat b + z‖ ≤ ‖flat b‖ + ‖z‖ := norm_add_le _ _
    _ = |b| + ‖z‖ := by rw [norm_flat]
    _ < c.V₀ + c.V₀ / 4 := by linarith
    _ ≤ 3 * c.V₀ / 2 := by linarith [c.hV₀_pos]

private lemma hv_lt_Ru_of {v : X} (hv : ‖v‖ < 3 * c.V₀ / 2) : ‖v‖ < c.R_u := by
  nlinarith [c.hCuV_lt_Ru, c.hC_u_ge, c.hV₀_pos]

private lemma hv_lt_Ru {b : ℝ} {z : X} (hb : |b| < c.V₀) (hz : ‖z‖ < c.Z₀) :
    ‖flat b + z‖ < c.R_u := c.hv_lt_Ru_of (c.hv_norm hb hz)

private lemma hu_norm_v (n : ℕ) {a : ℝ} {v : X} (ha' : |a| < c.A₀) (hv : ‖v‖ < 3 * c.V₀ / 2) :
    ‖flat a + statFluct p c.hL c.gp n a v‖ ≤ c.C_u * c.V₀ := by
  have hv_Rg : ‖v‖ < c.gp.R_g := lt_of_lt_of_le (c.hv_lt_Ru_of hv) (c.hR_u_eq ▸ min_le_left _ _)
  have hst := (norm_statFluct_le_Q c.hL c.gp n a hv_Rg).trans
    (mul_le_mul_of_nonneg_left ((norm_Q_le _).trans hv.le) (c.hC_st_eq ▸ c.hC_st))
  rw [← c.hC_st_eq] at hst
  calc ‖flat a + statFluct p c.hL c.gp n a v‖
      ≤ ‖flat a‖ + ‖statFluct p c.hL c.gp n a v‖ := norm_add_le _ _
    _ = |a| + ‖statFluct p c.hL c.gp n a v‖ := by rw [norm_flat]
    _ ≤ c.V₀ / 2 + c.C_st * (3 * c.V₀ / 2) := add_le_add (ha'.le.trans c.hA_le_V) hst
    _ ≤ c.C_u * c.V₀ := by rw [c.hC_u_eq]; nlinarith [c.gp.hC_v_pos, c.hC_st, c.hV₀_pos]

private lemma hu_lt_Ru_v (n : ℕ) {a : ℝ} {v : X} (ha' : |a| < c.A₀) (hv : ‖v‖ < 3 * c.V₀ / 2) :
    ‖flat a + statFluct p c.hL c.gp n a v‖ < c.R_u := by
  nlinarith [c.hu_norm_v n ha' hv, c.hCuV_lt_Ru, c.hC_u_pos, c.hV₀_pos]

private lemma hmax_uv (n : ℕ) {a b : ℝ} {z : X} (ha' : |a| < c.A₀) (hb : |b| < c.V₀) (hz : ‖z‖ < c.Z₀) :
    max ‖flat a + statFluct p c.hL c.gp n a (flat b + z)‖ ‖flat b + z‖ ≤ c.C_u * c.V₀ :=
  max_le (c.hu_norm_v n ha' (c.hv_norm hb hz))
    ((c.hv_norm hb hz).le.trans (by nlinarith [c.hC_u_ge, c.hV₀_pos]))

private lemma hsmall_mu (n : ℕ) {a b : ℝ} {z : X} (ha' : |a| < c.A₀) (hb : |b| < c.V₀) (hz : ‖z‖ < c.Z₀) :
    (μ p 1)⁻¹ * (c.M₁ * max ‖flat a + statFluct p c.hL c.gp n a (flat b + z)‖ ‖flat b + z‖) ≤ 1 / 2 := by
  have hm := c.hmax_uv n ha' hb hz
  have hK := c.hK2
  have h1 : (μ p 1)⁻¹ * (c.M₁ * (c.C_u * c.V₀)) ≤ c.K_small * c.V₀ := by
    have : 0 ≤ (μ p 1)⁻¹ * c.M₁ * c.C_u := by have := c.hμ1; have := c.hM₁; have := c.hC_u_pos; positivity
    have : 0 ≤ 2 * c.C_u * (c.gp.C_v + 1) * (c.M₁ + 1) := by have := c.hC_u_pos; have := c.gp.hC_v_pos; have := c.hM₁; positivity
    nlinarith [c.hV₀_pos]
  calc _ ≤ (μ p 1)⁻¹ * (c.M₁ * (c.C_u * c.V₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm c.hM₁) (inv_nonneg.mpr c.hμ1.le)
    _ ≤ c.K_small * c.V₀ := h1
    _ ≤ 1 / 2 := by linarith [c.hsmall_V]

private lemma hy1_small (n : ℕ) {a b da db : ℝ} {z : X}
    (ha' : |a| < c.A₀) (hb : |b| < c.V₀) (hz : ‖z‖ < c.Z₀) (hz0 : avg z = 0)
    (hda : |da| ≤ 1) (hdb : |db| ≤ 1) :
    ‖deriv (fun t => statFluct p c.hL c.gp n (a + t * da) (flat (b + t * db) + z)) 0‖ ≤
      2 * (μ p 1)⁻¹ * c.M₁ * c.C_u * c.V₀ := by
  have h := line_statFluct_bounds c.hL c.gp n c.hR_max c.hM₁ c.hM₂ c.hraw_sm c.hD_lin c.hD2_bd
    (da := da) (db := db) hz0 (c.hR_u_eq ▸ c.hv_lt_Ru hb hz)
    (c.hR_u_eq ▸ c.hu_lt_Ru_v n ha' (c.hv_norm hb hz)) (c.hsmall_mu n ha' hb hz)
  have hm := c.hmax_uv n ha' hb hz
  have hdm : max |da| |db| ≤ 1 := max_le hda hdb
  have hnn : 0 ≤ 2 * (μ p 1)⁻¹ * (c.M₁ * (c.C_u * c.V₀)) := by
    have := c.hμ1; have := c.hM₁; have := c.hC_u_pos; have := c.hV₀_pos; positivity
  calc _ ≤ 2 * (μ p 1)⁻¹ * (c.M₁ * max _ _) * max |da| |db| := h.1
    _ ≤ 2 * (μ p 1)⁻¹ * (c.M₁ * (c.C_u * c.V₀)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm c.hM₁)
          (mul_nonneg (by norm_num) (inv_nonneg.mpr c.hμ1.le))) hdm (by positivity) hnn
    _ = _ := by ring

private lemma hy1_le_one (n : ℕ) {a b da db : ℝ} {z : X}
    (ha' : |a| < c.A₀) (hb : |b| < c.V₀) (hz : ‖z‖ < c.Z₀) (hz0 : avg z = 0)
    (hda : |da| ≤ 1) (hdb : |db| ≤ 1) :
    ‖deriv (fun t => statFluct p c.hL c.gp n (a + t * da) (flat (b + t * db) + z)) 0‖ ≤ 1 := by
  refine (c.hy1_small n ha' hb hz hz0 hda hdb).trans ?_
  have hK := c.hK2
  have : 0 ≤ (μ p 1)⁻¹ * c.M₁ * c.C_u := by have := c.hμ1; have := c.hM₁; have := c.hC_u_pos; positivity
  have : 0 ≤ 2 * c.C_u * (c.gp.C_v + 1) * (c.M₁ + 1) := by have := c.hC_u_pos; have := c.gp.hC_v_pos; have := c.hM₁; positivity
  nlinarith [c.hsmall_V, c.hV₀_pos]

private lemma mem_raw (u v : X) (hu : ‖u‖ < c.R_u) (hv : ‖v‖ < c.R_u) :
    (u, v) ∈ Metric.ball (0 : X) (3 * c.R_max) ×ˢ Metric.ball (0 : X) (3 * c.R_max) :=
  ⟨by simpa [Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le hu (c.hR_u_eq ▸ min_le_right _ _),
   by simpa [Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le hv (c.hR_u_eq ▸ min_le_right _ _)⟩

private lemma statRes_contDiffAt_five (n : ℕ) {a : ℝ} {v : X} (ha' : |a| < c.A₀) (hv : ‖v‖ < 3 * c.V₀ / 2) :
    ContDiffAt ℝ 5 (fun q : ℝ × X => statRes p c.hL c.gp n q.1 q.2) (a, v) := by
  have hu_Ru := c.hu_lt_Ru_v n ha' hv
  have hv_Ru := c.hv_lt_Ru_of hv
  have hst_cd := contDiffAt_statFluct_five c.hL c.gp n a (lt_of_lt_of_le hv_Ru (c.hR_u_eq ▸ min_le_left _ _))
  have hev := statRes_eq_raw_eventually c.hL c.gp n
    (lt_of_lt_of_le hv_Ru (c.hR_u_eq ▸ min_le_left _ _))
    (lt_of_lt_of_le hu_Ru (c.hR_u_eq ▸ min_le_left _ _))
  have hR_cd := (c.hraw_sm.1.contDiffAt (c.hS.mem_nhds (c.mem_raw _ _ hu_Ru hv_Ru))).of_le
    (by norm_num : (5 : WithTop ℕ∞) ≤ 6)
  have hcomp := (avgCLM.contDiff.contDiffAt.of_le le_top).comp (a, v)
    (hR_cd.comp (a, v) (((flatCLM.contDiff.contDiffAt.of_le le_top).comp (a, v) contDiffAt_fst).add hst_cd
      |>.prodMk contDiffAt_snd))
  exact (hcomp.sub ((avgCLM.contDiff.contDiffAt.of_le le_top).comp (a, v) contDiffAt_snd)).congr_of_eventuallyEq hev

private lemma norm_graphU_le (n : ℕ) {a : ℝ} {v : X} (ha' : |a| < c.A₀) (hv : ‖v‖ < c.V₀) :
    ‖graphU p c.hL c.gp n a v‖ ≤ c.C_u * c.V₀ := by
  have hv_g : ‖v‖ < c.gp.V_g := lt_of_lt_of_le hv (c.hV_le_Vg.trans (by linarith [c.gp.hV_pos]))
  have hf := (norm_graphFluct_le_Q c.hL c.gp n a (lt_of_lt_of_le hv_g c.gp.hV_le_R)).trans
    (mul_le_mul_of_nonneg_left ((norm_Q_le v).trans hv.le) c.gp.hC_v_pos.le)
  calc ‖graphU p c.hL c.gp n a v‖ ≤ ‖flat a‖ + ‖graphFluct p c.hL c.gp n a v‖ := norm_add_le _ _
    _ = |a| + ‖graphFluct p c.hL c.gp n a v‖ := by rw [norm_flat]
    _ ≤ c.V₀ / 2 + c.gp.C_v * c.V₀ := add_le_add (ha'.le.trans c.hA_le_V) hf
    _ ≤ c.C_u * c.V₀ := by rw [c.hC_u_eq]; nlinarith [c.gp.hC_v_pos, c.hC_st, c.hV₀_pos]

private lemma speed_dv_bound (n : ℕ) (g : Chart) (hg : g.fluct = graphFluct p c.hL c.gp n)
    {a : ℝ} {v : X} (ha' : |a| < c.A₀) (hv : ‖v‖ < c.V₀) :
    fderiv ℝ (speed p n g a) v (flat 1) ∈ Icc (-(3 / 2) : ℝ) (-(1 / 2)) := by
  have ha_g : |a| < c.gp.A_g := lt_of_lt_of_le ha' c.hA_le_Ag
  have hv_g : ‖v‖ < c.gp.V_g := lt_of_lt_of_le hv (c.hV_le_Vg.trans (by linarith [c.gp.hV_pos]))
  have hev := speed_eq_raw_eventually c.hL c.gp n g hg ha_g hv_g
  have hu_le := c.norm_graphU_le n ha' hv
  have hu_Ru : ‖graphU p c.hL c.gp n a v‖ < c.R_u := by nlinarith [c.hCuV_lt_Ru, c.hC_u_pos, c.hV₀_pos]
  have hv_Ru : ‖v‖ < c.R_u := c.hv_lt_Ru_of (by linarith [c.hV₀_pos])
  have hmem := c.mem_raw _ _ hu_Ru hv_Ru
  have hRd := (c.hraw_sm.contDiffOn_one.differentiableOn one_ne_zero _ hmem).differentiableAt (c.hS.mem_nhds hmem)
  have hg_d : DifferentiableAt ℝ (fun q : ℝ × X => graphU p c.hL c.gp n q.1 q.2) (a, v) :=
    (contDiffAt_graphU_five c.hL c.gp n a (lt_of_lt_of_le hv_g c.gp.hV_le_R)).differentiableAt (by norm_num)
  have hDv_g : ‖fderiv ℝ (fun q : ℝ × X => graphU p c.hL c.gp n q.1 q.2) (a, v) (0, flat 1)‖ ≤ c.gp.C_v := by
    have hv_Rg : ‖v‖ < c.gp.R_g := lt_of_lt_of_le hv_g c.gp.hV_le_R
    have hlip : ∀ᶠ v' : X in 𝓝 v,
        ‖(graphU p c.hL c.gp n a v' - flat a) - (graphU p c.hL c.gp n a v - flat a)‖ ≤ c.gp.C_v * ‖v' - v‖ := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hv_Rg)] with v' hv'
      simpa only [graphU, add_sub_cancel_left] using graphFluct_lipschitz_v c.hL c.gp n a hv' hv_Rg
    have h := fderiv_snd_bound_of_lip (fun q : ℝ × X => graphU p c.hL c.gp n q.1 q.2)
      a v (flat a) c.gp.hC_v_pos.le hg_d hlip (flat 1)
    rwa [norm_flat, abs_one, mul_one] at h
  have hf_val : fderiv ℝ (speed p n g a) v (flat 1) =
      avgCLM (fderiv ℝ (fun w : X × X => rawNonlin p w.1 w.2) (graphU p c.hL c.gp n a v, v)
        (fderiv ℝ (fun q : ℝ × X => graphU p c.hL c.gp n q.1 q.2) (a, v) (0, flat 1), flat 1)) - avgCLM (flat 1) :=
    fderiv_speed_apply avgCLM (fun w : X × X => rawNonlin p w.1 w.2)
      (fun q : ℝ × X => graphU p c.hL c.gp n q.1 q.2) (speed p n g a) a v (flat 1) hRd hg_d hev
  rw [hf_val]
  have hDR := c.hD_lin _ _ (lt_of_lt_of_le hu_Ru (c.hR_u_eq ▸ min_le_right _ _))
    (lt_of_lt_of_le hv_Ru (c.hR_u_eq ▸ min_le_right _ _))
  have hvn : ‖(fderiv ℝ (fun q : ℝ × X => graphU p c.hL c.gp n q.1 q.2) (a, v) (0, flat 1), flat 1)‖ ≤ c.gp.C_v + 1 := by
    rw [Prod.norm_def, norm_flat, abs_one]; exact max_le (by linarith) (by linarith [c.gp.hC_v_pos])
  have hbd : |avgCLM (fderiv ℝ (fun w : X × X => rawNonlin p w.1 w.2) (graphU p c.hL c.gp n a v, v)
      (fderiv ℝ (fun q : ℝ × X => graphU p c.hL c.gp n q.1 q.2) (a, v) (0, flat 1), flat 1))| ≤ 1 / 2 := by
    calc _ ≤ (c.M₁ * (c.C_u * c.V₀)) * (c.gp.C_v + 1) :=
          (lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) _ 0).trans ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hDR.trans (mul_le_mul_of_nonneg_left (max_le hu_le (by nlinarith [c.hC_u_ge, c.hV₀_pos])) c.hM₁))
              hvn (norm_nonneg _) (by have := c.hM₁; have := c.hC_u_pos; have := c.hV₀_pos; positivity)))
      _ ≤ c.K_small * c.V₀ := by
          have hM_le : c.M₁ * c.C_u * (c.gp.C_v + 1) ≤ c.K_small := by
            have h1 : 0 ≤ 32 * (μ p 1)⁻¹ * c.M₁ * c.C_u := by have := c.hμ1; have := c.hM₁; have := c.hC_u_pos; positivity
            have h2 : c.M₁ * c.C_u * (c.gp.C_v + 1) ≤ 2 * c.C_u * (c.gp.C_v + 1) * (c.M₁ + 1) := by
              have : 0 ≤ c.C_u * (c.gp.C_v + 1) := by have := c.hC_u_pos; have := c.gp.hC_v_pos; positivity
              nlinarith [c.hM₁]
            linarith [c.hK2]
          nlinarith [c.hV₀_pos]
      _ ≤ 1 / 2 := by linarith [c.hsmall_V]
  have havg1 : avgCLM (flat 1) = 1 := by change flat 1 0 = 1; simp [flat_apply]
  rw [havg1]
  rw [abs_le] at hbd; constructor <;> linarith

private lemma statRes_lip_z_bound (n : ℕ) {a b : ℝ} {z₁ z₂ : X}
    (ha' : |a| < c.A₀) (hb : |b| < c.V₀) (hz₁ : ‖z₁‖ < c.Z₀) (hz₂ : ‖z₂‖ < c.Z₀) :
    |statRes p c.hL c.gp n a (flat b + z₁) - statRes p c.hL c.gp n a (flat b + z₂)| ≤ c.C_z * ‖z₁ - z₂‖ := by
  have hv1 := c.hv_lt_Ru hb hz₁; have hv2 := c.hv_lt_Ru hb hz₂
  have hu1 := c.hu_lt_Ru_v n ha' (c.hv_norm hb hz₁); have hu2 := c.hu_lt_Ru_v n ha' (c.hv_norm hb hz₂)
  have hm1 := c.mem_raw _ _ hu1 hv1; have hm2 := c.mem_raw _ _ hu2 hv2
  have hr1 := (statRes_eq_raw_eventually c.hL c.gp n
    (lt_of_lt_of_le hv1 (c.hR_u_eq ▸ min_le_left _ _))
    (lt_of_lt_of_le hu1 (c.hR_u_eq ▸ min_le_left _ _))).self_of_nhds
  have hr2 := (statRes_eq_raw_eventually c.hL c.gp n
    (lt_of_lt_of_le hv2 (c.hR_u_eq ▸ min_le_left _ _))
    (lt_of_lt_of_le hu2 (c.hR_u_eq ▸ min_le_left _ _))).self_of_nhds
  have hR_lip := ((convex_ball (0 : X) (3 * c.R_max)).prod (convex_ball (0 : X) (3 * c.R_max)))
    |>.norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (c.hraw_sm.contDiffOn_one.differentiableOn one_ne_zero w hw).differentiableAt (c.hS.mem_nhds hw))
    (fun w hw => (c.hD_lin w.1 w.2
      (by simpa [Metric.mem_ball, dist_zero_right] using hw.1)
      (by simpa [Metric.mem_ball, dist_zero_right] using hw.2)).trans
      (mul_le_mul_of_nonneg_left (max_le
        (by simpa [Metric.mem_ball, dist_zero_right] using hw.1 : ‖w.1‖ < 3 * c.R_max).le
        (by simpa [Metric.mem_ball, dist_zero_right] using hw.2 : ‖w.2‖ < 3 * c.R_max).le) c.hM₁))
    hm2 hm1
  have hst_lip := statFluct_lipschitz_v c.hL c.gp n a
    (lt_of_lt_of_le hv1 (c.hR_u_eq ▸ min_le_left _ _))
    (lt_of_lt_of_le hv2 (c.hR_u_eq ▸ min_le_left _ _))
  have hv_sub : (flat b + z₁) - (flat b + z₂) = z₁ - z₂ := by abel
  have hpair_le : ‖(flat a + statFluct p c.hL c.gp n a (flat b + z₁), flat b + z₁) -
      (flat a + statFluct p c.hL c.gp n a (flat b + z₂), flat b + z₂)‖ ≤ (1 + c.C_st) * ‖z₁ - z₂‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ (by change ‖(flat b + z₁) - (flat b + z₂)‖ ≤ _; rw [hv_sub]; nlinarith [c.hC_st, norm_nonneg (z₁ - z₂)])
    change ‖(flat a + statFluct p c.hL c.gp n a (flat b + z₁)) - (flat a + statFluct p c.hL c.gp n a (flat b + z₂))‖ ≤ _
    rw [add_sub_add_left_eq_sub]
    have hs1 : ‖statFluct p c.hL c.gp n a (flat b + z₁) - statFluct p c.hL c.gp n a (flat b + z₂)‖ ≤
        c.C_st * ‖(flat b + z₁) - (flat b + z₂)‖ := by rw [c.hC_st_eq]; exact hst_lip
    rw [hv_sub] at hs1; linarith [norm_nonneg (z₁ - z₂)]
  dsimp only at hr1 hr2
  rw [hr1, hr2]
  have hsub_eq : (avgCLM (rawNonlin p (flat a + statFluct p c.hL c.gp n a (flat b + z₁)) (flat b + z₁)) - avgCLM (flat b + z₁)) -
      (avgCLM (rawNonlin p (flat a + statFluct p c.hL c.gp n a (flat b + z₂)) (flat b + z₂)) - avgCLM (flat b + z₂)) =
      avgCLM (rawNonlin p (flat a + statFluct p c.hL c.gp n a (flat b + z₁)) (flat b + z₁) -
        rawNonlin p (flat a + statFluct p c.hL c.gp n a (flat b + z₂)) (flat b + z₂)) - avgCLM (z₁ - z₂) := by
    have ha1 := map_sub avgCLM
      (rawNonlin p (flat a + statFluct p c.hL c.gp n a (flat b + z₁)) (flat b + z₁))
      (rawNonlin p (flat a + statFluct p c.hL c.gp n a (flat b + z₂)) (flat b + z₂))
    have ha2 : avgCLM (z₁ - z₂) = avgCLM (flat b + z₁) - avgCLM (flat b + z₂) := by
      rw [← map_sub, hv_sub]
    linarith
  rw [hsub_eq]
  calc _ ≤ |avgCLM (rawNonlin p (flat a + statFluct p c.hL c.gp n a (flat b + z₁)) (flat b + z₁) -
          rawNonlin p (flat a + statFluct p c.hL c.gp n a (flat b + z₂)) (flat b + z₂))| + |avgCLM (z₁ - z₂)| := abs_sub _ _
    _ ≤ ‖rawNonlin p (flat a + statFluct p c.hL c.gp n a (flat b + z₁)) (flat b + z₁) -
          rawNonlin p (flat a + statFluct p c.hL c.gp n a (flat b + z₂)) (flat b + z₂)‖ + ‖z₁ - z₂‖ :=
        add_le_add (lp.norm_apply_le_norm (by simp) _ 0) (lp.norm_apply_le_norm (by simp) _ 0)
    _ ≤ (c.M₁ * (3 * c.R_max)) * ((1 + c.C_st) * ‖z₁ - z₂‖) + ‖z₁ - z₂‖ :=
        add_le_add (hR_lip.trans (mul_le_mul_of_nonneg_left hpair_le (by have := c.hM₁; have := c.hR_max; positivity))) le_rfl
    _ ≤ c.C_z * ‖z₁ - z₂‖ := by rw [c.hC_z_eq]; linarith

private lemma statRes_da_bound (n : ℕ) {a b : ℝ} {z : X}
    (ha' : |a| < c.A₀) (hb : |b| < c.V₀) (hz : ‖z‖ < c.Z₀) (hz0 : avg z = 0) :
    |deriv (fun a' => statRes p c.hL c.gp n a' (flat b + z)) a| ≤ c.M₁ * c.C_u * c.V₀ * 2 := by
  obtain ⟨_, _, hr1, _⟩ := line_statFluct_bounds c.hL c.gp n c.hR_max c.hM₁ c.hM₂ c.hraw_sm c.hD_lin c.hD2_bd
    (da := 1) (db := 0) hz0 (c.hR_u_eq ▸ c.hv_lt_Ru hb hz)
    (c.hR_u_eq ▸ c.hu_lt_Ru_v n ha' (c.hv_norm hb hz)) (c.hsmall_mu n ha' hb hz)
  have hhy1 := c.hy1_le_one n (da := 1) (db := 0) ha' hb hz hz0 (by norm_num) (by norm_num)
  have hder_eq : deriv (fun a' => statRes p c.hL c.gp n a' (flat b + z)) a =
      deriv (fun t => statRes p c.hL c.gp n (a + t * 1) (flat (b + t * 0) + z)) 0 := by
    let f : ℝ → ℝ := fun a' => statRes p c.hL c.gp n a' (flat b + z)
    have hfn : (fun t => statRes p c.hL c.gp n (a + t * 1) (flat (b + t * 0) + z)) = fun t => f (t + a) :=
      funext fun t => by simp [f, add_comm]
    have h := deriv_comp_add_const f a 0
    rw [zero_add] at h
    rw [hfn, h]
  rw [hder_eq, hr1, sub_zero]
  have hDR := (c.hD_lin _ _ (lt_of_lt_of_le (c.hu_lt_Ru_v n ha' (c.hv_norm hb hz)) (c.hR_u_eq ▸ min_le_right _ _))
    (lt_of_lt_of_le (c.hv_lt_Ru hb hz) (c.hR_u_eq ▸ min_le_right _ _))).trans
    (mul_le_mul_of_nonneg_left (c.hmax_uv n ha' hb hz) c.hM₁)
  have hvn : ‖(flat 1 + deriv (fun t => statFluct p c.hL c.gp n (a + t * 1) (flat (b + t * 0) + z)) 0, flat 0)‖ ≤ 2 := by
    rw [flat_zero, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact (norm_add_le _ _).trans (by rw [norm_flat, abs_one]; linarith)
  exact ((lp.norm_apply_le_norm (by simp) _ 0).trans ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hDR hvn (norm_nonneg _) (by have := c.hM₁; have := c.hC_u_pos; have := c.hV₀_pos; positivity)))).trans_eq (by ring)

private lemma statRes_da_zero_bound (n : ℕ) {b : ℝ} {z : X}
    (hb : |b| < c.V₀) (hz : ‖z‖ < c.Z₀) (hz0 : avg z = 0) :
    |deriv (fun a' => statRes p c.hL c.gp n a' (flat b + z)) 0| ≤ c.C_a0 * (|b| + ‖z‖) := by
  have ha0 : |(0 : ℝ)| < c.A₀ := by simpa using c.hA₀_pos
  obtain ⟨_, _, hr1, _⟩ := line_statFluct_bounds c.hL c.gp n c.hR_max c.hM₁ c.hM₂ c.hraw_sm c.hD_lin c.hD2_bd
    (da := 1) (db := 0) hz0 (c.hR_u_eq ▸ c.hv_lt_Ru hb hz)
    (c.hR_u_eq ▸ c.hu_lt_Ru_v n ha0 (c.hv_norm hb hz)) (c.hsmall_mu n ha0 hb hz)
  have hhy1 := c.hy1_le_one n (da := 1) (db := 0) ha0 hb hz hz0 (by norm_num) (by norm_num)
  have hder_eq : deriv (fun a' => statRes p c.hL c.gp n a' (flat b + z)) 0 =
      deriv (fun t => statRes p c.hL c.gp n (0 + t * 1) (flat (b + t * 0) + z)) 0 := by
    have hf : (fun t => statRes p c.hL c.gp n (0 + t * 1) (flat (b + t * 0) + z)) =
        fun t => statRes p c.hL c.gp n t (flat b + z) := funext fun t => by simp
    rw [hf]
  rw [hder_eq, hr1, sub_zero]
  have hv_le : ‖flat b + z‖ ≤ |b| + ‖z‖ := (norm_add_le _ _).trans_eq (by rw [norm_flat])
  have hQ_le : ‖Q (flat b + z)‖ ≤ ‖z‖ := by
    have hq : Q (flat b + z) = z := by
      ext j; simp only [Q, lp.coeFn_sub, Pi.sub_apply, flat_apply, avg, lp.coeFn_add, Pi.add_apply]
      by_cases hj : j = 0
      · subst hj; simp [show z 0 = 0 from hz0]
      · simp [hj]
    rw [hq]
  have hv_Rg : ‖flat b + z‖ < c.gp.R_g := lt_of_lt_of_le (c.hv_lt_Ru hb hz) (c.hR_u_eq ▸ min_le_left _ _)
  have hu_le : ‖flat 0 + statFluct p c.hL c.gp n 0 (flat b + z)‖ ≤ c.C_st * ‖z‖ := by
    rw [flat_zero, zero_add, c.hC_st_eq]
    exact (norm_statFluct_le_Q c.hL c.gp n 0 hv_Rg).trans
      (mul_le_mul_of_nonneg_left hQ_le (c.hC_st_eq ▸ c.hC_st))
  have hmax : max ‖flat 0 + statFluct p c.hL c.gp n 0 (flat b + z)‖ ‖flat b + z‖ ≤ (1 + c.C_st) * (|b| + ‖z‖) :=
    max_le (hu_le.trans (by nlinarith [c.hC_st, abs_nonneg b, norm_nonneg z]))
      (hv_le.trans (by nlinarith [c.hC_st, abs_nonneg b, norm_nonneg z]))
  have hDR := (c.hD_lin _ _ (lt_of_lt_of_le (c.hu_lt_Ru_v n ha0 (c.hv_norm hb hz)) (c.hR_u_eq ▸ min_le_right _ _))
    (lt_of_lt_of_le (c.hv_lt_Ru hb hz) (c.hR_u_eq ▸ min_le_right _ _))).trans
    (mul_le_mul_of_nonneg_left hmax c.hM₁)
  have hvn : ‖(flat 1 + deriv (fun t => statFluct p c.hL c.gp n (0 + t * 1) (flat (b + t * 0) + z)) 0, flat 0)‖ ≤ 2 := by
    rw [flat_zero, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact (norm_add_le _ _).trans (by rw [norm_flat, abs_one]; linarith)
  calc _ ≤ (c.M₁ * ((1 + c.C_st) * (|b| + ‖z‖))) * 2 :=
        (lp.norm_apply_le_norm (by simp) _ 0).trans ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hDR hvn (norm_nonneg _) (by have := c.hM₁; have := c.hC_st; positivity)))
    _ ≤ c.C_a0 * (|b| + ‖z‖) := by rw [c.hC_a0_eq]; nlinarith [abs_nonneg b, norm_nonneg z]

private lemma statRes_daa_bound (n : ℕ) {a b : ℝ} {z : X}
    (ha' : |a| < c.A₀) (hb : |b| < c.V₀) (hz : ‖z‖ < c.Z₀) (hz0 : avg z = 0) :
    iteratedDeriv 2 (fun a' => statRes p c.hL c.gp n a' (flat b + z)) a ∈ Icc (3 / 2 : ℝ) (5 / 2) := by
  obtain ⟨_, hy2, _, hr2⟩ := line_statFluct_bounds c.hL c.gp n c.hR_max c.hM₁ c.hM₂ c.hraw_sm c.hD_lin c.hD2_bd
    (da := 1) (db := 0) hz0 (c.hR_u_eq ▸ c.hv_lt_Ru hb hz)
    (c.hR_u_eq ▸ c.hu_lt_Ru_v n ha' (c.hv_norm hb hz)) (c.hsmall_mu n ha' hb hz)
  have hder2_eq : iteratedDeriv 2 (fun a' => statRes p c.hL c.gp n a' (flat b + z)) a =
      iteratedDeriv 2 (fun t => statRes p c.hL c.gp n (a + t * 1) (flat (b + t * 0) + z)) 0 := by
    let f : ℝ → ℝ := fun a' => statRes p c.hL c.gp n a' (flat b + z)
    have hfn : (fun t => statRes p c.hL c.gp n (a + t * 1) (flat (b + t * 0) + z)) = fun t => f (t + a) :=
      funext fun t => by simp [f, add_comm]
    have h := congrFun (iteratedDeriv_comp_add_const 2 f a) 0
    rw [zero_add] at h
    rw [hfn, h]
  rw [hder2_eq, hr2]
  set y1 := deriv (fun t => statFluct p c.hL c.gp n (a + t * 1) (flat (b + t * 0) + z)) 0
  set y2 := iteratedDeriv 2 (fun t => statFluct p c.hL c.gp n (a + t * 1) (flat (b + t * 0) + z)) 0
  set u₀ := flat a + statFluct p c.hL c.gp n a (flat b + z)
  set v₀ := flat b + z
  set R : X × X → X := fun w => rawNonlin p w.1 w.2
  have hhy1 := c.hy1_small n (da := 1) (db := 0) ha' hb hz hz0 (by norm_num) (by norm_num)
  have hy1_le1 := c.hy1_le_one n (da := 1) (db := 0) ha' hb hz hz0 (by norm_num) (by norm_num)
  have hy2_le : ‖y2‖ ≤ 2 * (μ p 1)⁻¹ * c.M₂ * 4 := hy2.trans (by
    simp only [abs_zero, abs_one, max_eq_left zero_le_one]
    have : (1 + ‖y1‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg y1]
    have := c.hμ1; have := c.hM₂; gcongr)
  have hm := c.hmax_uv n ha' hb hz
  have hmem_uv := c.mem_raw u₀ v₀ (c.hu_lt_Ru_v n ha' (c.hv_norm hb hz)) (c.hv_lt_Ru hb hz)
  have hD2_lip : ‖fderiv ℝ (fderiv ℝ R) (u₀, v₀) - fderiv ℝ (fderiv ℝ R) (0, 0)‖ ≤ c.M₃ * ‖(u₀, v₀)‖ :=
    c.hD2_lip (u₀, v₀) hmem_uv
  have hvn2 : ‖(flat 1, (0 : X))‖ = 1 := by rw [Prod.norm_def, norm_flat, abs_one, norm_zero, max_eq_left zero_le_one]
  have he1 : ‖fderiv ℝ R (u₀, v₀) (y2, 0)‖ ≤ c.M₁ * c.C_u * c.V₀ * (2 * (μ p 1)⁻¹ * c.M₂ * 4) := by
    have hDR := (c.hD_lin u₀ v₀ (lt_of_lt_of_le (c.hu_lt_Ru_v n ha' (c.hv_norm hb hz)) (c.hR_u_eq ▸ min_le_right _ _))
      (lt_of_lt_of_le (c.hv_lt_Ru hb hz) (c.hR_u_eq ▸ min_le_right _ _))).trans
      (mul_le_mul_of_nonneg_left hm c.hM₁)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact (mul_le_mul hDR hy2_le (norm_nonneg _) (by have := c.hM₁; have := c.hC_u_pos; have := c.hV₀_pos; positivity)).trans_eq (by ring)
  have he2 : ‖fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat 1 + y1, flat 0) (flat 1 + y1, flat 0) -
      fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat 1, 0) (flat 1, 0)‖ ≤ c.M₂ * 16 * ‖y1‖ := by
    have hfz : flat 0 = (0 : X) := flat_zero
    have hsp : (flat 1 + y1, (0 : X)) = (flat 1, (0 : X)) + (y1, 0) := by ext <;> simp
    have hdiff : fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat 1 + y1, flat 0) (flat 1 + y1, flat 0) -
        fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat 1, 0) (flat 1, 0) =
        fderiv ℝ (fderiv ℝ R) (u₀, v₀) (y1, 0) (flat 1 + y1, 0) +
        fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat 1, 0) (y1, 0) := by
      rw [hfz, hsp, map_add, map_add, add_apply, add_apply, map_add]; abel
    rw [hdiff]
    have hvn1 : ‖(flat 1 + y1, (0 : X))‖ ≤ 2 := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact (norm_add_le _ _).trans (by rw [norm_flat, abs_one]; linarith)
    have hvn3 : ‖(y1, (0 : X))‖ = ‖y1‖ := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    have hD2m := c.hD2_bd (u₀, v₀) hmem_uv
    have hb1 := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hD2m hvn3.le (norm_nonneg _) c.hM₂))
      hvn1 (norm_nonneg _) (by have := c.hM₂; positivity))
    have hb2 := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hD2m hvn2.le (norm_nonneg _) c.hM₂))
      hvn3.le (norm_nonneg _) (by have := c.hM₂; positivity))
    exact (norm_add_le _ _).trans (by nlinarith [norm_nonneg y1, c.hM₂])
  have he3 : ‖fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat 1, 0) (flat 1, 0) -
      fderiv ℝ (fderiv ℝ R) (0, 0) (flat 1, 0) (flat 1, 0)‖ ≤ c.M₃ * (c.C_u * c.V₀) :=
    norm_fderiv_sub_apply2 (fderiv ℝ (fderiv ℝ R) (u₀, v₀)) (fderiv ℝ (fderiv ℝ R) (0, 0)) (flat 1, 0)
      (hD2_lip.trans (mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact hm) c.hM₃)) hvn2
  have htot : |avgCLM (fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat 1 + y1, flat 0) (flat 1 + y1, flat 0) +
      fderiv ℝ R (u₀, v₀) (y2, 0)) - 2| ≤ 1 / 2 := by
    conv_lhs => rw [← c.hd11_0, ← map_sub]
    have havg_bd : |avgCLM ((fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat 1 + y1, flat 0) (flat 1 + y1, flat 0) +
          fderiv ℝ R (u₀, v₀) (y2, 0)) -
          fderiv ℝ (fderiv ℝ R) (0, 0) (flat 1, 0) (flat 1, 0))| ≤
        ‖(fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat 1 + y1, flat 0) (flat 1 + y1, flat 0) +
          fderiv ℝ R (u₀, v₀) (y2, 0)) -
          fderiv ℝ (fderiv ℝ R) (0, 0) (flat 1, 0) (flat 1, 0)‖ :=
      lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) _ 0
    refine havg_bd.trans ?_
    have h1 := norm_add_le
      (fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat 1 + y1, flat 0) (flat 1 + y1, flat 0) -
       fderiv ℝ (fderiv ℝ R) (0, 0) (flat 1, 0) (flat 1, 0))
      (fderiv ℝ R (u₀, v₀) (y2, 0))
    have h2 := norm_sub_le_norm_sub_add_norm_sub
      (fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat 1 + y1, flat 0) (flat 1 + y1, flat 0))
      (fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat 1, 0) (flat 1, 0))
      (fderiv ℝ (fderiv ℝ R) (0, 0) (flat 1, 0) (flat 1, 0))
    have heq : (fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat 1 + y1, flat 0) (flat 1 + y1, flat 0) +
        fderiv ℝ R (u₀, v₀) (y2, 0)) - fderiv ℝ (fderiv ℝ R) (0, 0) (flat 1, 0) (flat 1, 0) =
      (fderiv ℝ (fderiv ℝ R) (u₀, v₀) (flat 1 + y1, flat 0) (flat 1 + y1, flat 0) -
        fderiv ℝ (fderiv ℝ R) (0, 0) (flat 1, 0) (flat 1, 0)) + fderiv ℝ R (u₀, v₀) (y2, 0) := by abel
    rw [heq]
    have := c.hM₂
    have hM2y : c.M₂ * 16 * ‖y1‖ ≤ c.M₂ * 16 * (2 * (μ p 1)⁻¹ * c.M₁ * c.C_u) * c.V₀ := by
      have := mul_le_mul_of_nonneg_left hhy1 (by have := c.hM₂; positivity : 0 ≤ c.M₂ * 16); linarith
    have hM3v : c.M₃ * (c.C_u * c.V₀) ≤ c.M₃ * c.C_u * 2 * c.V₀ := by
      have : 0 ≤ c.M₃ * c.C_u * c.V₀ := by have := c.hM₃; have := c.hC_u_pos; have := c.hV₀_pos; positivity
      linarith
    have hK3v := mul_le_mul_of_nonneg_right c.hK3 c.hV₀_pos.le
    linarith [h1, h2, he1, he2, he3, hM2y, hM3v, hK3v, c.hsmall_V, c.hV₀_pos]
  rw [abs_le] at htot; constructor <;> linarith

private lemma statRes_db_bound (n : ℕ) {a b : ℝ} {z : X}
    (ha' : |a| < c.A₀) (hb : |b| < c.V₀) (hz : ‖z‖ < c.Z₀) (hz0 : avg z = 0) :
    deriv (fun b' => statRes p c.hL c.gp n a (flat b' + z)) b ∈ Icc (-(3 / 2) : ℝ) (-(1 / 2)) := by
  obtain ⟨_, _, hr1, _⟩ := line_statFluct_bounds c.hL c.gp n c.hR_max c.hM₁ c.hM₂ c.hraw_sm c.hD_lin c.hD2_bd
    (da := 0) (db := 1) hz0 (c.hR_u_eq ▸ c.hv_lt_Ru hb hz)
    (c.hR_u_eq ▸ c.hu_lt_Ru_v n ha' (c.hv_norm hb hz)) (c.hsmall_mu n ha' hb hz)
  have hhy1 := c.hy1_le_one n (da := 0) (db := 1) ha' hb hz hz0 (by norm_num) (by norm_num)
  have hDR := (c.hD_lin _ _ (lt_of_lt_of_le (c.hu_lt_Ru_v n ha' (c.hv_norm hb hz)) (c.hR_u_eq ▸ min_le_right _ _))
    (lt_of_lt_of_le (c.hv_lt_Ru hb hz) (c.hR_u_eq ▸ min_le_right _ _))).trans
    (mul_le_mul_of_nonneg_left (c.hmax_uv n ha' hb hz) c.hM₁)
  have hder_eq : deriv (fun b' => statRes p c.hL c.gp n a (flat b' + z)) b =
      deriv (fun t => statRes p c.hL c.gp n (a + t * 0) (flat (b + t * 1) + z)) 0 := by
    let f : ℝ → ℝ := fun b' => statRes p c.hL c.gp n a (flat b' + z)
    have hfn : (fun t => statRes p c.hL c.gp n (a + t * 0) (flat (b + t * 1) + z)) = fun t => f (t + b) :=
      funext fun t => by simp [f, add_comm]
    have h := deriv_comp_add_const f b 0
    rw [zero_add] at h
    rw [hfn, h]
  rw [hder_eq, hr1]
  have hvn : ‖(flat 0 + deriv (fun t => statFluct p c.hL c.gp n (a + t * 0) (flat (b + t * 1) + z)) 0, flat 1)‖ ≤ 2 := by
    rw [flat_zero, zero_add, Prod.norm_def, norm_flat, abs_one]; exact max_le (by linarith [hhy1]) (by norm_num)
  have hbd : |avgCLM (fderiv ℝ (fun w : X × X => rawNonlin p w.1 w.2)
      (flat a + statFluct p c.hL c.gp n a (flat b + z), flat b + z)
      (flat 0 + deriv (fun t => statFluct p c.hL c.gp n (a + t * 0) (flat (b + t * 1) + z)) 0, flat 1))| ≤ 1 / 2 := by
    calc _ ≤ (c.M₁ * (c.C_u * c.V₀)) * 2 := (lp.norm_apply_le_norm (by simp) _ 0).trans
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hDR hvn (norm_nonneg _) (by have := c.hM₁; have := c.hC_u_pos; have := c.hV₀_pos; positivity)))
      _ ≤ c.K_small * c.V₀ := by
          have hM2_le : 2 * c.M₁ * c.C_u ≤ c.K_small := by
            have h1 : 0 ≤ 32 * (μ p 1)⁻¹ * c.M₁ * c.C_u := by have := c.hμ1; have := c.hM₁; have := c.hC_u_pos; positivity
            have h2 : 2 * c.M₁ * c.C_u ≤ 2 * c.C_u * (c.gp.C_v + 1) * (c.M₁ + 1) := by
              have : c.M₁ ≤ (c.gp.C_v + 1) * (c.M₁ + 1) := by nlinarith [c.gp.hC_v_pos, c.hM₁]
              nlinarith [c.hC_u_pos]
            linarith [c.hK2]
          nlinarith [c.hV₀_pos]
      _ ≤ 1 / 2 := by linarith [c.hsmall_V]
  rw [abs_le] at hbd; constructor <;> linarith

private lemma statRes_az_small_bound (n : ℕ) {a : ℝ} {z : X}
    (ha' : |a| < c.A₀) (hz : ‖z‖ < c.Z₀) (_hz0 : avg z = 0) :
    |statRes p c.hL c.gp n a z| ≤ c.V₀ / 8 := by
  have hb0_V : |(0 : ℝ)| < c.V₀ := by rw [abs_zero]; exact c.hV₀_pos
  have hz0_Z : ‖(0 : X)‖ < c.Z₀ := by rw [norm_zero]; exact c.hZ₀_pos
  have h1 : |statRes p c.hL c.gp n a z - statRes p c.hL c.gp n a 0| ≤ c.C_z * ‖z‖ := by
    simpa [flat_zero] using c.statRes_lip_z_bound n (b := 0) ha' hb0_V hz hz0_Z
  have h2 : |statRes p c.hL c.gp n a 0 - statRes p c.hL c.gp n 0 0| ≤ (c.M₁ * c.C_u * c.V₀ * 2) * |a| := by
    have h0_lt : ‖(0 : X)‖ < 3 * c.V₀ / 2 := by rw [norm_zero]; linarith [c.hV₀_pos]
    have hdiff : ∀ x ∈ Ioo (-c.A₀) c.A₀, DifferentiableAt ℝ (fun a' => statRes p c.hL c.gp n a' 0) x := fun x hx => by
      have hcd : ContDiffAt ℝ 5 (fun q : ℝ × X => statRes p c.hL c.gp n q.1 q.2) (x, (0 : X)) :=
        c.statRes_contDiffAt_five n (abs_lt.mpr hx) h0_lt
      exact (hcd.comp x (contDiffAt_id.prodMk (contDiffAt_const (c := (0 : X))))).differentiableAt (by norm_num)
    have h := (convex_Ioo (-c.A₀) c.A₀).norm_image_sub_le_of_norm_deriv_le hdiff
      (fun x hx => by
        rw [Real.norm_eq_abs]
        have h := c.statRes_da_bound n (b := 0) (abs_lt.mpr hx) hb0_V hz0_Z (by simp [avg])
        rwa [flat_zero, zero_add] at h)
      (abs_lt.mp (by rw [abs_zero]; exact c.hA₀_pos)) (abs_lt.mp ha')
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
  have hres0 : statRes p c.hL c.gp n 0 0 = 0 := by
    simpa [flat_zero, f_zero c.ha] using statRes_flat c.hL c.gp n (a := 0) (b := 0)
      (by simpa using c.gp.hA_pos) (by simpa using c.gp.hV_pos)
  rw [hres0, sub_zero] at h2
  have hCz_bd : c.C_z * ‖z‖ ≤ c.V₀ / 16 := by
    have hpos := c.hC_z_pos
    calc c.C_z * ‖z‖ ≤ c.C_z * (c.V₀ / (16 * c.C_z)) := by gcongr; exact hz.le.trans c.hZ_le_Cz
      _ = c.V₀ / 16 := by field_simp [hpos.ne']
  have hA_bd : (c.M₁ * c.C_u * c.V₀ * 2) * |a| ≤ c.V₀ / 16 := by
    have hpos : 0 < c.M₁ * c.C_u * 2 * c.V₀ + 1 := by have := c.hM₁; have := c.hC_u_pos; have := c.hV₀_pos; positivity
    calc (c.M₁ * c.C_u * c.V₀ * 2) * |a|
        ≤ (c.M₁ * c.C_u * 2 * c.V₀ + 1) * (c.V₀ / (16 * (c.M₁ * c.C_u * 2 * c.V₀ + 1))) :=
          mul_le_mul (by linarith) (ha'.le.trans c.hA_le_sm) (abs_nonneg a) hpos.le
      _ = c.V₀ / 16 := by field_simp [hpos.ne']
  have htri : |statRes p c.hL c.gp n a z| ≤
      |statRes p c.hL c.gp n a z - statRes p c.hL c.gp n a 0| + |statRes p c.hL c.gp n a 0| := by
    simpa [sub_zero] using abs_sub_le (statRes p c.hL c.gp n a z) (statRes p c.hL c.gp n a 0) 0
  linarith

private lemma statRes_d2_line_bound (n : ℕ) {a b da db : ℝ} {z : X}
    (ha' : |a| < c.A₀) (hb : |b| < c.V₀) (hz : ‖z‖ < c.Z₀) (hz0 : avg z = 0)
    (hda : |da| ≤ 1) (hdb : |db| ≤ 1) :
    |iteratedDeriv 2 (fun t => statRes p c.hL c.gp n (a + t * da) (flat (b + t * db) + z)) 0| ≤ c.C_2 := by
  obtain ⟨_, hy2, _, hr2⟩ := line_statFluct_bounds c.hL c.gp n c.hR_max c.hM₁ c.hM₂ c.hraw_sm c.hD_lin c.hD2_bd
    (da := da) (db := db) hz0 (c.hR_u_eq ▸ c.hv_lt_Ru hb hz)
    (c.hR_u_eq ▸ c.hu_lt_Ru_v n ha' (c.hv_norm hb hz)) (c.hsmall_mu n ha' hb hz)
  rw [hr2]
  set y1 := deriv (fun t => statFluct p c.hL c.gp n (a + t * da) (flat (b + t * db) + z)) 0
  set y2 := iteratedDeriv 2 (fun t => statFluct p c.hL c.gp n (a + t * da) (flat (b + t * db) + z)) 0
  have hhy1 := c.hy1_le_one n (da := da) (db := db) ha' hb hz hz0 hda hdb
  have hdm : max |da| |db| ≤ 1 := max_le hda hdb
  have hy2_le : ‖y2‖ ≤ 2 * (μ p 1)⁻¹ * c.M₂ * 4 := hy2.trans (by
    have : (max |da| |db| + ‖y1‖) ^ 2 ≤ 4 := by
      have hle : max |da| |db| + ‖y1‖ ≤ 2 := by linarith
      have hnn : 0 ≤ max |da| |db| + ‖y1‖ := add_nonneg (le_trans (abs_nonneg da) (le_max_left |da| |db|)) (norm_nonneg y1)
      nlinarith
    have := c.hμ1; have := c.hM₂; gcongr)
  have hvn : ‖(flat da + y1, flat db)‖ ≤ 2 := by
    have hsp : (flat da + y1, flat db) = (flat da, flat db) + (y1, 0) := by ext <;> simp
    rw [hsp]; refine (norm_add_le _ _).trans ?_
    rw [Prod.norm_def, Prod.norm_def, norm_flat, norm_flat, norm_zero, max_eq_left (norm_nonneg _)]; linarith
  have hmem_uv := c.mem_raw _ _ (c.hu_lt_Ru_v n ha' (c.hv_norm hb hz)) (c.hv_lt_Ru hb hz)
  have hCuV_le1 : c.C_u * c.V₀ ≤ 1 := by
    have hCu_le_K : c.C_u ≤ c.K_small := by
      have h1 : 0 ≤ 32 * (μ p 1)⁻¹ * c.M₁ * c.C_u := by have := c.hμ1; have := c.hM₁; have := c.hC_u_pos; positivity
      have h2 : c.C_u ≤ 2 * c.C_u * (c.gp.C_v + 1) * (c.M₁ + 1) := by
        have h3 : 1 ≤ (c.gp.C_v + 1) * (c.M₁ + 1) := by nlinarith [c.gp.hC_v_pos, c.hM₁]
        nlinarith [c.hC_u_pos]
      linarith [c.hK2]
    nlinarith [c.hsmall_V, c.hV₀_pos]
  have hDR : ‖fderiv ℝ (fun w : X × X => rawNonlin p w.1 w.2)
      (flat a + statFluct p c.hL c.gp n a (flat b + z), flat b + z)‖ ≤ c.M₁ :=
    (c.hD_lin _ _ (lt_of_lt_of_le (c.hu_lt_Ru_v n ha' (c.hv_norm hb hz)) (c.hR_u_eq ▸ min_le_right _ _))
      (lt_of_lt_of_le (c.hv_lt_Ru hb hz) (c.hR_u_eq ▸ min_le_right _ _))).trans
      (by have := c.hmax_uv n ha' hb hz; have := c.hM₁; nlinarith)
  have hb1 : ‖fderiv ℝ (fderiv ℝ (fun w : X × X => rawNonlin p w.1 w.2))
      (flat a + statFluct p c.hL c.gp n a (flat b + z), flat b + z)
      (flat da + y1, flat db) (flat da + y1, flat db)‖ ≤ c.M₂ * 4 :=
    (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (c.hD2_bd _ hmem_uv) hvn (norm_nonneg _) c.hM₂))
      hvn (norm_nonneg _) (by have := c.hM₂; positivity)).trans_eq (by ring))
  have hb2 : ‖fderiv ℝ (fun w : X × X => rawNonlin p w.1 w.2)
      (flat a + statFluct p c.hL c.gp n a (flat b + z), flat b + z) (y2, 0)‖ ≤
      c.M₁ * (2 * (μ p 1)⁻¹ * c.M₂ * 4) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact mul_le_mul hDR hy2_le (norm_nonneg _) c.hM₁
  have havg_bd : |avgCLM (fderiv ℝ (fderiv ℝ (fun w : X × X => rawNonlin p w.1 w.2))
      (flat a + statFluct p c.hL c.gp n a (flat b + z), flat b + z)
      (flat da + y1, flat db) (flat da + y1, flat db) +
      fderiv ℝ (fun w : X × X => rawNonlin p w.1 w.2)
      (flat a + statFluct p c.hL c.gp n a (flat b + z), flat b + z) (y2, 0))| ≤
      ‖fderiv ℝ (fderiv ℝ (fun w : X × X => rawNonlin p w.1 w.2))
        (flat a + statFluct p c.hL c.gp n a (flat b + z), flat b + z)
        (flat da + y1, flat db) (flat da + y1, flat db) +
      fderiv ℝ (fun w : X × X => rawNonlin p w.1 w.2)
        (flat a + statFluct p c.hL c.gp n a (flat b + z), flat b + z) (y2, 0)‖ :=
    lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) _ 0
  refine havg_bd.trans ((norm_add_le _ _).trans ?_)
  rw [c.hC_2_eq]; linarith

private lemma hd1_f_small_bound {u v : X} (hu : ‖u‖ ≤ c.C_u * c.V₀) (hv : ‖v‖ ≤ c.C_u * c.V₀)
    (x : ℝ) (_hx : x ∈ domK p) :
    |fderiv ℝ p.f (value p u x, value p v x, 0) (1, 0, 0)| ≤ μ p 1 / 16 := by
  apply c.hd1_near
  have h1 : |value p u x| < c.δ_d1 := by
    have hV := (le_div_iff₀ (by have := c.hC_u_pos; have := c.hC_sob; positivity : 0 < 2 * c.C_u * c.C_sob + 1)).mp c.hV_le_d1
    calc |value p u x| ≤ c.C_sob * ‖u‖ := c.hsob u x
      _ ≤ c.C_sob * (c.C_u * c.V₀) := mul_le_mul_of_nonneg_left hu c.hC_sob.le
      _ < c.δ_d1 := by nlinarith [c.hδ_d1, c.hV₀_pos]
  have h2 : |value p v x| < c.δ_d1 := by
    have hV := (le_div_iff₀ (by have := c.hC_u_pos; have := c.hC_sob; positivity : 0 < 2 * c.C_u * c.C_sob + 1)).mp c.hV_le_d1
    calc |value p v x| ≤ c.C_sob * ‖v‖ := c.hsob v x
      _ ≤ c.C_sob * (c.C_u * c.V₀) := mul_le_mul_of_nonneg_left hv c.hC_sob.le
      _ < c.δ_d1 := by nlinarith [c.hδ_d1, c.hV₀_pos]
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero]
  exact max_lt h1 (max_lt h2 c.hδ_d1)

private lemma hD_u_F_small_bound (n : ℕ) {u v : X} (hu : ‖u‖ ≤ c.C_u * c.V₀) (hv : ‖v‖ ≤ c.C_u * c.V₀) :
    ‖fderiv ℝ (fun u' => F p n 0 u' v) u‖ ≤ μ p 1 / 32 := by
  have hu_Ru : ‖u‖ < c.R_u := by nlinarith [c.hCuV_lt_Ru, c.hC_u_pos, c.hV₀_pos]
  have hv_Ru : ‖v‖ < c.R_u := by nlinarith [c.hCuV_lt_Ru, c.hC_u_pos, c.hV₀_pos]
  have hu_Rg : ‖u‖ < c.gp.R_g := lt_of_lt_of_le hu_Ru (c.hR_u_eq ▸ min_le_left _ _)
  have hv_Rg : ‖v‖ < c.gp.R_g := lt_of_lt_of_le hv_Ru (c.hR_u_eq ▸ min_le_left _ _)
  have hev : (fun u' => F p n 0 u' v) =ᶠ[𝓝 u] fun u' => projCLM n (rawNonlin p u' v) - proj n v := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hu_Rg)] with u' hu'
    have hcut := c.gp.hcut_eq n u' v hu'.le hv_Rg
    rw [cutoffNonlin_eq_proj_raw_of_lt c.gp.hR_pos n hu'] at hcut
    exact eq_sub_of_add_eq hcut.symm
  have hmem := c.mem_raw u v hu_Ru hv_Ru
  have hRd := (c.hraw_sm.contDiffOn_one.differentiableOn one_ne_zero _ hmem).differentiableAt (c.hS.mem_nhds hmem)
  have hDR := (c.hD_lin u v (lt_of_lt_of_le hu_Ru (c.hR_u_eq ▸ min_le_right _ _))
    (lt_of_lt_of_le hv_Ru (c.hR_u_eq ▸ min_le_right _ _))).trans
    (mul_le_mul_of_nonneg_left (max_le hu hv) c.hM₁)
  have hM_le : c.M₁ * (c.C_u * c.V₀) ≤ μ p 1 / 32 := by
    have h1 : 32 * (μ p 1)⁻¹ * c.M₁ * c.C_u * c.V₀ ≤ c.K_small * c.V₀ := by
      have : 0 ≤ 2 * c.C_u * (c.gp.C_v + 1) * (c.M₁ + 1) := by have := c.hC_u_pos; have := c.gp.hC_v_pos; have := c.hM₁; positivity
      nlinarith [c.hK2, c.hV₀_pos]
    have h2 : 32 * (μ p 1)⁻¹ * (c.M₁ * (c.C_u * c.V₀)) ≤ 1 := by linarith [c.hsmall_V]
    have h3 := mul_le_mul_of_nonneg_left h2 (by have := c.hμ1; positivity : 0 ≤ μ p 1 / 32)
    have hne : μ p 1 ≠ 0 := c.hμ1.ne'
    have : μ p 1 / 32 * (32 * (μ p 1)⁻¹ * (c.M₁ * (c.C_u * c.V₀))) = c.M₁ * (c.C_u * c.V₀) := by field_simp [hne]
    linarith
  exact fderiv_comp_inl_norm (projCLM n) (fun w : X × X => rawNonlin p w.1 w.2)
    (fun u' => F p n 0 u' v) u v (proj n v) hRd hev
    (fun w => by rw [projCLM_eq_proj]; exact norm_proj_le n w)
    (hDR.trans hM_le) (by have := c.hμ1; positivity)

end RawFoldCtx

/-! ### 4. Bundled rank-uniform fold bounds -/

structure FoldBoundsData (p : Model) where
  hL : 0 < p.L
  gp : GraphParams p
  A₀ : ℝ
  V₀ : ℝ
  Z₀ : ℝ
  C_2 : ℝ
  C_z : ℝ
  C_a0 : ℝ
  C_u : ℝ
  hA₀_pos : 0 < A₀
  hV₀_pos : 0 < V₀
  hZ₀_pos : 0 < Z₀
  hA₀_le : A₀ ≤ gp.A_g
  hV₀_le : V₀ ≤ gp.V_g
  hZ₀_le : Z₀ ≤ V₀ / 2
  hC_2_ge : 1 ≤ C_2
  hC_z_pos : 0 < C_z
  hC_a0_pos : 0 < C_a0
  hC_u_ge : 2 ≤ C_u
  hC_u_pos : 0 < C_u
  hCuV_lt_Rg : C_u * V₀ < gp.R_g
  hnorm_graphU_le : ∀ n : ℕ, ∀ a : ℝ, ∀ v : X, |a| < A₀ → ‖v‖ < V₀ →
    ‖graphU p hL gp n a v‖ ≤ C_u * V₀
  hnorm_statU_le : ∀ n : ℕ, ∀ a b : ℝ, ∀ z : X, |a| < A₀ → |b| < V₀ → ‖z‖ < Z₀ → avg z = 0 →
    ‖flat a + statFluct p hL gp n a (flat b + z)‖ ≤ C_u * V₀
  hstat_norm : ∀ n : ℕ, ∀ a b : ℝ, ∀ z : X,
    |a| < A₀ → |b| < V₀ → ‖z‖ < Z₀ → avg z = 0 →
    ‖flat a + statFluct p hL gp n a (flat b + z)‖ < gp.R_g
  hres_cd : ∀ n : ℕ, ∀ a : ℝ, ∀ v : X, |a| < A₀ → ‖v‖ < V₀ →
    ContDiffAt ℝ 5 (fun q : ℝ × X => statRes p hL gp n q.1 q.2) (a, v)
  hres_cd_az : ∀ n : ℕ, ∀ a b : ℝ, ∀ z : X,
    |a| < A₀ → |b| < V₀ → ‖z‖ < Z₀ →
    ContDiffAt ℝ 5 (fun q : (ℝ × X) × ℝ => statRes p hL gp n q.1.1 (flat q.2 + q.1.2)) ((a, z), b)
  hspeed_dv : ∀ n : ℕ, ∀ g : Chart, g.fluct = graphFluct p hL gp n →
    ∀ a : ℝ, ∀ v : X, |a| < A₀ → ‖v‖ < V₀ →
    fderiv ℝ (speed p n g a) v (flat 1) ∈ Icc (-(3 / 2) : ℝ) (-(1 / 2))
  hres_db : ∀ n : ℕ, ∀ a b : ℝ, ∀ z : X,
    |a| < A₀ → |b| < V₀ → ‖z‖ < Z₀ → avg z = 0 →
    deriv (fun b' => statRes p hL gp n a (flat b' + z)) b ∈ Icc (-(3 / 2) : ℝ) (-(1 / 2))
  hres_da_small : ∀ n : ℕ, ∀ a b : ℝ, ∀ z : X,
    |a| < A₀ → |b| < V₀ → ‖z‖ < Z₀ → avg z = 0 →
    |deriv (fun a' => statRes p hL gp n a' (flat b + z)) a| ≤ 1 / (32 * C_2)
  hres_da_zero : ∀ n : ℕ, ∀ b : ℝ, ∀ z : X,
    |b| < V₀ → ‖z‖ < Z₀ → avg z = 0 →
    |deriv (fun a' => statRes p hL gp n a' (flat b + z)) 0| ≤ C_a0 * (|b| + ‖z‖)
  hres_az_small : ∀ n : ℕ, ∀ a : ℝ, ∀ z : X,
    |a| < A₀ → ‖z‖ < Z₀ → avg z = 0 →
    |statRes p hL gp n a z| ≤ V₀ / 8
  hres_daa : ∀ n : ℕ, ∀ a b : ℝ, ∀ z : X,
    |a| < A₀ → |b| < V₀ → ‖z‖ < Z₀ → avg z = 0 →
    iteratedDeriv 2 (fun a' => statRes p hL gp n a' (flat b + z)) a ∈ Icc (3 / 2 : ℝ) (5 / 2)
  hres_d2_line : ∀ n : ℕ, ∀ a b da db : ℝ, ∀ z : X,
    |a| < A₀ → |b| < V₀ → ‖z‖ < Z₀ → avg z = 0 → |da| ≤ 1 → |db| ≤ 1 →
    |iteratedDeriv 2 (fun t => statRes p hL gp n (a + t * da) (flat (b + t * db) + z)) 0| ≤ C_2
  hres_lip_z : ∀ n : ℕ, ∀ a b : ℝ, ∀ z₁ z₂ : X,
    |a| < A₀ → |b| < V₀ → ‖z₁‖ < Z₀ → ‖z₂‖ < Z₀ → avg z₁ = 0 → avg z₂ = 0 →
    |statRes p hL gp n a (flat b + z₁) - statRes p hL gp n a (flat b + z₂)| ≤ C_z * ‖z₁ - z₂‖
  hres_zero : ∀ n : ℕ, statRes p hL gp n 0 0 = 0
  hf_d2_a : ∀ a b : ℝ, |a| < A₀ → |b| < V₀ →
    iteratedDeriv 2 (fun a' => p.f (a', b, 0)) a ∈ Icc (3 / 2 : ℝ) (5 / 2)
  hsafe_small : ∀ u v : X, ‖u‖ ≤ C_u * V₀ → ‖v‖ ≤ C_u * V₀ → safe p 0 u v
  hd1_f_small : ∀ u v : X, ‖u‖ ≤ C_u * V₀ → ‖v‖ ≤ C_u * V₀ →
    ∀ x ∈ domK p, |fderiv ℝ p.f (value p u x, value p v x, 0) (1, 0, 0)| ≤ μ p 1 / 16
  hD_u_F_small : ∀ n : ℕ, ∀ u v : X, ‖u‖ ≤ C_u * V₀ → ‖v‖ ≤ C_u * V₀ →
    ‖fderiv ℝ (fun u' => F p n 0 u' v) u‖ ≤ μ p 1 / 32

private lemma exists_delta_d1_small {p : Model} (ha : admissible p) :
    ∃ δ > (0 : ℝ), ∀ x : ℝ × ℝ × ℝ, ‖x‖ < δ → |fderiv ℝ p.f x (1, 0, 0)| ≤ μ p 1 / 16 := by
  have hH_cd : ContDiffAt ℝ ∞ p.H (0, 0, 0) := ha.2.2.choose_spec.2.self_of_nhds.1.1
  have hlin_cd : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ => x.1 ^ 2 - x.2.1) (0, 0, 0) :=
    (contDiffAt_fst.pow 2).sub (contDiffAt_fst.comp _ contDiffAt_snd)
  have hf_cd : ContDiffAt ℝ ∞ p.f (0, 0, 0) := hlin_cd.add hH_cd
  have hcont : ContinuousAt (fun x : ℝ × ℝ × ℝ => fderiv ℝ p.f x (1, 0, 0)) (0, 0, 0) :=
    ((hf_cd.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const).continuousAt
  have hev : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (0, 0, 0), |fderiv ℝ p.f x (1, 0, 0)| < μ p 1 / 16 := by
    have h0 : fderiv ℝ p.f (0, 0, 0) (1, 0, 0) = 0 := d1_f_zero ha
    exact (continuous_abs.continuousAt.comp hcont).eventually (by
      change ∀ᶠ y in 𝓝 |fderiv ℝ p.f (0, 0, 0) (1, 0, 0)|, y < μ p 1 / 16
      rw [h0, abs_zero]; exact gt_mem_nhds (by have := mu_pos ha.1 one_pos; positivity))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  exact ⟨δ, hδ, fun x hx => (hball x (by rw [Metric.mem_ball, show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, dist_zero_right]; exact hx)).le⟩

private def buildCtx {p : Model} (ha : admissible p) : RawFoldCtx p :=
  let gp := buildGraphParams ha
  let hraw := exists_rawNonlin_uniform_bounds ha
  let R_max := Classical.choose hraw
  let hR_spec := Classical.choose_spec hraw
  let M₁ := Classical.choose hR_spec.2
  let hM₁_spec := Classical.choose_spec hR_spec.2
  let M₂ := Classical.choose hM₁_spec.2.2.1.2.2.2.1
  let hM₂_spec := Classical.choose_spec hM₁_spec.2.2.1.2.2.2.1
  let M₃ := Classical.choose hM₁_spec.2.2.1.2.2.2.2.2.2.2.1
  let hM₃_spec := Classical.choose_spec hM₁_spec.2.2.1.2.2.2.2.2.2.2.1
  let hsob_ex := sobolev_embed_continuous p ha.1
  let C_sob := Classical.choose hsob_ex
  let hsob_spec := Classical.choose_spec hsob_ex
  let hd1_ex := exists_delta_d1_small ha
  let δ_d1 := Classical.choose hd1_ex
  let hd1_spec := Classical.choose_spec hd1_ex
  let R_u := min gp.R_g (3 * R_max)
  let C_st := 2 * (μ p 1)⁻¹ * (1 + gp.C₁ * gp.R_g)
  let C_u := 2 * C_st + 2 * gp.C_v + 4
  let C_2 := M₂ * 4 + M₁ * (2 * (μ p 1)⁻¹ * M₂ * 4) + 1
  let C_z := M₁ * (3 * R_max) * (1 + C_st) + 1
  let C_a0 := 2 * M₁ * (1 + C_st) + 1
  let K_small := max (32 * C_2 * (2 * M₁ * C_u + 1))
    (max (32 * (μ p 1)⁻¹ * M₁ * C_u + 2 * C_u * (gp.C_v + 1) * (M₁ + 1) + 1)
      (M₂ * 16 * (2 * (μ p 1)⁻¹ * M₁ * C_u) + M₁ * C_u * (2 * (μ p 1)⁻¹ * M₂ * 4) + M₃ * C_u * 2 + 1))
  let V₀ := min (gp.V_g / 2) (min (R_u / (4 * C_u)) (min (1 / (16 * K_small)) (δ_d1 / (2 * C_u * C_sob + 1))))
  let A₀ := min gp.A_g (min (V₀ / 2) (V₀ / (16 * (M₁ * C_u * 2 * V₀ + 1))))
  let Z₀ := min (V₀ / 4) (V₀ / (16 * C_z))
  have hμ1 : 0 < μ p 1 := mu_pos ha.1 one_pos
  have hR_max : 0 < R_max := hR_spec.1
  have hM₁ : 0 ≤ M₁ := hM₁_spec.1
  have hM₂ : 0 ≤ M₂ := hM₂_spec.1
  have hM₃ : 0 ≤ M₃ := hM₃_spec.1
  have hC_sob : 0 < C_sob := hsob_spec.1
  have hδ_d1 : 0 < δ_d1 := hd1_spec.1
  have hC_st : 0 ≤ C_st := by have := gp.hC₁_pos; have := gp.hR_pos; positivity
  have hC_u : 0 < C_u := by have := gp.hC_v_pos; positivity
  have hC_2 : 1 ≤ C_2 := le_add_of_nonneg_left (by positivity)
  have hC_z : 0 < C_z := by positivity
  have hR_u : 0 < R_u := lt_min gp.hR_pos (by positivity)
  have hK_pos : 0 < K_small := lt_of_lt_of_le (by have := gp.hC_v_pos; positivity)
    ((le_max_left _ _).trans (le_max_right _ _))
  have hV₀_pos : 0 < V₀ := lt_min (by linarith [gp.hV_pos])
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  { ha := ha, gp := gp, R_max := R_max, M₁ := M₁, M₂ := M₂, M₃ := M₃
    C_sob := C_sob, δ_d1 := δ_d1
    hR_max := hR_max, hM₁ := hM₁, hM₂ := hM₂, hM₃ := hM₃
    hC_sob := hC_sob, hδ_d1 := hδ_d1
    hsob := hsob_spec.2, hd1_near := hd1_spec.2
    hsafe := hM₁_spec.2.1, hraw_sm := hM₁_spec.2.2.1, hD_lin := hM₁_spec.2.2.2
    hD2_bd := hM₂_spec.2
    hD2_lip := fun z hz => by
      have hS : IsOpen (Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max)) :=
        Metric.isOpen_ball.prod Metric.isOpen_ball
      have h0m : ((0 : X), (0 : X)) ∈ Metric.ball (0 : X) (3 * R_max) ×ˢ Metric.ball (0 : X) (3 * R_max) :=
        ⟨Metric.mem_ball_self (by positivity), Metric.mem_ball_self (by positivity)⟩
      have h := norm_fderiv_diff_le_of_second_bound ((convex_ball _ _).prod (convex_ball _ _)) hM₃
        (fun w hw => (hM₁_spec.2.2.1.2.2.2.2.2.2.2.2.contDiffOn_one.differentiableOn one_ne_zero w hw).differentiableAt (hS.mem_nhds hw))
        hM₃_spec.2 h0m hz
      rwa [show (0, (0 : X)) = (0 : X × X) from rfl, sub_zero] at h
    hd11_0 := rawNonlin_d11_zero ha hR_max hM₁_spec.2.1 hM₁_spec.2.2.1
    R_u := R_u, C_st := C_st, C_u := C_u, C_2 := C_2, C_z := C_z, C_a0 := C_a0
    K_small := K_small, V₀ := V₀, A₀ := A₀, Z₀ := Z₀
    hR_u_eq := rfl, hC_st_eq := rfl, hC_u_eq := rfl, hC_2_eq := rfl
    hC_z_eq := rfl, hC_a0_eq := rfl, hK_ge := le_rfl
    hV₀_pos := hV₀_pos
    hA₀_pos := lt_min gp.hA_pos (lt_min (by linarith) (by positivity))
    hZ₀_pos := lt_min (by linarith) (by positivity)
    hV_le_Vg := min_le_left _ _
    hV_le_Ru := (min_le_right _ _).trans (min_le_left _ _)
    hV_le_K := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    hV_le_d1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    hA_le_Ag := min_le_left _ _
    hA_le_V := (min_le_right _ _).trans (min_le_left _ _)
    hA_le_sm := (min_le_right _ _).trans (min_le_right _ _)
    hZ_le_V := min_le_left _ _
    hZ_le_Cz := min_le_right _ _ }

private def foldBoundsOfCtx {p : Model} (c : RawFoldCtx p) : FoldBoundsData p :=
  { hL := c.hL, gp := c.gp, A₀ := c.A₀, V₀ := c.V₀, Z₀ := c.Z₀
    C_2 := c.C_2, C_z := c.C_z, C_a0 := c.C_a0, C_u := c.C_u
    hA₀_pos := c.hA₀_pos, hV₀_pos := c.hV₀_pos, hZ₀_pos := c.hZ₀_pos
    hA₀_le := c.hA_le_Ag, hV₀_le := c.hV_le_Vg.trans (by linarith [c.gp.hV_pos])
    hZ₀_le := c.hZ_le_V.trans (by linarith [c.hV₀_pos])
    hC_2_ge := c.hC_2_ge, hC_z_pos := c.hC_z_pos, hC_a0_pos := c.hC_a0_pos,
    hC_u_ge := c.hC_u_ge, hC_u_pos := c.hC_u_pos
    hCuV_lt_Rg := lt_of_lt_of_le (by nlinarith [c.hCuV_lt_Ru, c.hC_u_pos, c.hV₀_pos]) (c.hR_u_eq ▸ min_le_left _ _)
    hnorm_graphU_le := fun n _ _ ha' hv => c.norm_graphU_le n ha' hv
    hnorm_statU_le := fun n _ _ _ ha' hb hz _ => c.hu_norm_v n ha' (c.hv_norm hb hz)
    hstat_norm := fun n _ _ _ ha' hb hz _ =>
      lt_of_lt_of_le (c.hu_lt_Ru_v n ha' (c.hv_norm hb hz)) (c.hR_u_eq ▸ min_le_left _ _)
    hres_cd := fun n _ _ ha' hv => c.statRes_contDiffAt_five n ha' (by linarith [c.hV₀_pos])
    hres_cd_az := fun n a b z ha' hb hz => by
      have h1 : ContDiffAt ℝ 5 (fun q : ℝ × X => statRes p c.hL c.gp n q.1 q.2) (a, flat b + z) :=
        c.statRes_contDiffAt_five n ha' (c.hv_norm hb hz)
      have hflat : ContDiffAt ℝ 5 (fun q : (ℝ × X) × ℝ => flat q.2) ((a, z), b) := by
        have h0 : ContDiffAt ℝ 5 (fun q : (ℝ × X) × ℝ => flatCLM q.2) ((a, z), b) :=
          (flatCLM.contDiff.contDiffAt.of_le le_top).comp ((a, z), b) contDiffAt_snd
        have heq : (fun q : (ℝ × X) × ℝ => flatCLM q.2) = fun q : (ℝ × X) × ℝ => flat q.2 :=
          funext fun q => flatCLM_apply q.2
        exact heq ▸ h0
      have h2 : ContDiffAt ℝ 5 (fun q : (ℝ × X) × ℝ => (q.1.1, flat q.2 + q.1.2)) ((a, z), b) :=
        (contDiffAt_fst.comp ((a, z), b) contDiffAt_fst).prodMk
          (hflat.add (contDiffAt_snd.comp ((a, z), b) contDiffAt_fst))
      have hcomp := h1.comp ((a, z), b) h2
      exact hcomp
    hspeed_dv := fun n g hg _ _ ha' hv => c.speed_dv_bound n g hg ha' hv
    hres_db := fun n _ _ _ ha' hb hz hz0 => c.statRes_db_bound n ha' hb hz hz0
    hres_da_small := fun n _ _ _ ha' hb hz hz0 => by
      refine (c.statRes_da_bound n ha' hb hz hz0).trans ?_
      have hpos : 0 < 32 * c.C_2 := by linarith [c.hC_2_ge]
      rw [le_div_iff₀ hpos]
      have h1 : 32 * c.C_2 * (2 * c.M₁ * c.C_u) * c.V₀ ≤ c.K_small * c.V₀ := by
        nlinarith [c.hK1, c.hV₀_pos, c.hC_2_ge]
      linarith [c.hsmall_V]
    hres_da_zero := fun n _ _ hb hz hz0 => c.statRes_da_zero_bound n hb hz hz0
    hres_az_small := fun n _ _ ha' hz hz0 => c.statRes_az_small_bound n ha' hz hz0
    hres_daa := fun n _ _ _ ha' hb hz hz0 => c.statRes_daa_bound n ha' hb hz hz0
    hres_d2_line := fun n _ _ _ _ _ ha' hb hz hz0 hda hdb => c.statRes_d2_line_bound n ha' hb hz hz0 hda hdb
    hres_lip_z := fun n _ _ _ _ ha' hb hz₁ hz₂ _ _ => c.statRes_lip_z_bound n ha' hb hz₁ hz₂
    hres_zero := fun n => by
      simpa [flat_zero, f_zero c.ha] using statRes_flat c.hL c.gp n (a := 0) (b := 0)
        (by simpa using c.gp.hA_pos) (by simpa using c.gp.hV_pos)
    hf_d2_a := fun a b ha' hb => by
      have hev : (fun a' : ℝ => p.f (a', b, 0)) =ᶠ[𝓝 a] fun a' : ℝ => statRes p c.hL c.gp 0 a' (flat b + 0) := by
        filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (lt_of_lt_of_le ha' c.hA_le_Ag))] with a' ha''
        rw [add_zero]
        exact (statRes_flat c.hL c.gp 0 ha'' (lt_of_lt_of_le hb (c.hV_le_Vg.trans (by linarith [c.gp.hV_pos])))).symm
      rw [hev.iteratedDeriv_eq 2]
      exact c.statRes_daa_bound 0 ha' hb (by simpa using c.hZ₀_pos) (by simp [avg])
    hsafe_small := fun u v hu hv =>
      c.hsafe u v
        (lt_of_lt_of_le (by nlinarith [c.hCuV_lt_Ru, c.hC_u_pos, c.hV₀_pos]) (c.hR_u_eq ▸ min_le_right _ _))
        (lt_of_lt_of_le (by nlinarith [c.hCuV_lt_Ru, c.hC_u_pos, c.hV₀_pos]) (c.hR_u_eq ▸ min_le_right _ _))
    hd1_f_small := fun _ _ hu hv x hx => c.hd1_f_small_bound hu hv x hx
    hD_u_F_small := fun n _ _ hu hv => c.hD_u_F_small_bound n hu hv }

@[no_expose] def buildFoldBounds {p : Model} (ha : admissible p) : FoldBoundsData p :=
  foldBoundsOfCtx (buildCtx ha)

end FoldExit.Geometry
