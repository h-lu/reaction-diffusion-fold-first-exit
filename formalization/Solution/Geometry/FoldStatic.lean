module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.Bridge
public import Solution.Geometry.CutoffNemytskii
public import Solution.Geometry.Graph
public import Solution.Geometry.GraphInvariance
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! # Static Elliptic Reduction & Uniform Bounds (Lemma 3.2, Part I)

Constructs the rank-uniform static fluctuation `statFluct` and static residual `statRes`
for the equilibrium equation `Δu + F(u, v) = 0`:
- `oneSubCLE`: invertible perturbation `(1 - L)` for `‖L‖ ≤ 1/2`, with `‖(1 - L)⁻¹‖ ≤ 2`
- `statFluct`, `statFluct_eq`, `statFluct_unique`, `avg_statFluct`, `proj_statFluct`,
  `statFluct_flat`, `norm_statFluct_le_Q`, `contDiffAt_statFluct_five`
- `statRes`, `speed_eq_zero_iff_statRes_eq_zero`, `statRes_flat`
- Rank-uniform `C^3` bounds on `statFluct` and `statRes` in `(a, b)` along `flat 1`,
  plus `fderiv ℝ (speed p n g a) v (flat 1) ∈ [-3/2, -1/2]`.
-/

noncomputable section
open Filter Topology Set
open scoped Classical ContDiff

namespace FoldExit.Geometry

open FoldExit.Spectral FoldExit.PDE

/-! ### 1. Invertibility of `1 - L` for `‖L‖ ≤ 1/2` -/

lemma oneSubCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) (hL : ‖L‖ ≤ 1 / 2) :
    ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = 1 - L ∧ ‖e.symm.toContinuousLinearMap‖ ≤ 2 := by
  have hlt : ‖L‖ < 1 := lt_of_le_of_lt hL (by norm_num)
  have hu : IsUnit (1 - L) := isUnit_one_sub_of_norm_lt_one hlt
  let u := hu.unit
  let e : E ≃L[ℝ] E :=
    { toLinearMap := (1 - L).toLinearMap
      invFun := (u⁻¹ : (E →L[ℝ] E)ˣ).val
      left_inv := fun x => by
        have h : (u⁻¹ : (E →L[ℝ] E)ˣ).val * (1 - L) = 1 := u.inv_val
        have := congrArg (fun T : E →L[ℝ] E => T x) h
        exact this
      right_inv := fun x => by
        have h : (1 - L) * (u⁻¹ : (E →L[ℝ] E)ˣ).val = 1 := u.val_inv
        have := congrArg (fun T : E →L[ℝ] E => T x) h
        exact this
      continuous_toFun := (1 - L).continuous
      continuous_invFun := (u⁻¹ : (E →L[ℝ] E)ˣ).val.continuous }
  have hnorm : ‖e.symm.toContinuousLinearMap‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
    set x := e.symm y
    have hx : x - L x = y := by
      have h := e.apply_symm_apply y
      change (1 - L) x = y at h
      simpa using h
    have h1 : ‖x‖ - ‖L x‖ ≤ ‖y‖ := by rw [← hx]; exact norm_sub_norm_le x (L x)
    have h2 : ‖L x‖ ≤ (1 / 2) * ‖x‖ := (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg x))
    change ‖x‖ ≤ 2 * ‖y‖
    linarith
  exact ⟨e, rfl, hnorm⟩

lemma opNorm_fderiv_le_of_lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ : E} {L : E →L[ℝ] F} {C : ℝ}
    (hC : 0 ≤ C) (hf : HasFDerivAt f L x₀) (hlip : ∀ h : E, ‖f (x₀ + h) - f x₀‖ ≤ C * ‖h‖) :
    ‖L‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun h => ?_
  by_cases hh : h = 0
  · simp [hh]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlo := Asymptotics.isLittleO_iff.mp hf.isLittleO (c := ε / ‖h‖) (div_pos hε (norm_pos_iff.mpr hh))
  have htend : Tendsto (fun t : ℝ => x₀ + t • h) (𝓝[>] 0) (𝓝 x₀) := by
    have hc : Continuous (fun t : ℝ => x₀ + t • h) := continuous_const.add (continuous_id.smul continuous_const)
    have h0 : x₀ + (0 : ℝ) • h = x₀ := by simp
    have ht : Tendsto (fun t : ℝ => x₀ + t • h) (𝓝[>] 0) (𝓝 (x₀ + (0 : ℝ) • h)) :=
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at ht
  have hev := (htend.eventually hlo).and self_mem_nhdsWithin
  obtain ⟨t, ht_lo, ht_pos⟩ := hev.exists
  have hsmul : ‖x₀ + t • h - x₀‖ = t * ‖h‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
  rw [hsmul, add_sub_cancel_left, map_smul] at ht_lo
  have hdiv : ε / ‖h‖ * (t * ‖h‖) = ε * t := by field_simp [(norm_pos_iff.mpr hh).ne']
  rw [hdiv] at ht_lo
  have hlip_t := hlip (t • h)
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at hlip_t
  have htri : t * ‖L h‖ ≤ ‖f (x₀ + t • h) - f x₀ - t • L h‖ + ‖f (x₀ + t • h) - f x₀‖ := by
    calc t * ‖L h‖ = ‖t • L h‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ = ‖(f (x₀ + t • h) - f x₀) - (f (x₀ + t • h) - f x₀ - t • L h)‖ := by congr 1; abel
      _ ≤ ‖f (x₀ + t • h) - f x₀‖ + ‖f (x₀ + t • h) - f x₀ - t • L h‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have htot : t * ‖L h‖ ≤ t * (C * ‖h‖ + ε) := by linarith
  exact le_of_mul_le_mul_left htot ht_pos

/-! ### 2. Static fluctuation `statFluct` -/

def statPhi (p : Model) (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) (v y : X) : X :=
  -invLapQ p hL (proj n v) + invLapQ p hL (Q (cutoffNonlin p gp.R_g n (flat a + y, v)))

lemma statPhi_contracting {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    ContractingWith (1 / 2 : NNReal) (statPhi p hL gp n a v) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_⟩
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, statPhi]
  have hsub : (-invLapQ p hL (proj n v) + invLapQ p hL (Q (cutoffNonlin p gp.R_g n (flat a + y₁, v)))) -
      (-invLapQ p hL (proj n v) + invLapQ p hL (Q (cutoffNonlin p gp.R_g n (flat a + y₂, v)))) =
      invLapQ p hL (Q (cutoffNonlin p gp.R_g n (flat a + y₁, v) -
        cutoffNonlin p gp.R_g n (flat a + y₂, v))) := by
    rw [← QCLM_eq_Q, ← QCLM_eq_Q, ← QCLM_eq_Q, map_sub, map_sub]; abel
  rw [hsub]
  have hdiff : ∀ w : X, DifferentiableAt ℝ (fun u' => cutoffNonlin p gp.R_g n (u', v)) w := fun w =>
    DifferentiableAt.comp (g := cutoffNonlin p gp.R_g n) (f := fun u' => (u', v)) w
      (((gp.hcut_smooth n).contDiffOn_one.differentiableOn one_ne_zero (w, v)
        ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩).differentiableAt
        ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
          ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩))
      ((hasFDerivAt_id w).prodMk (hasFDerivAt_const v w)).differentiableAt
  have hcut_lip : ‖cutoffNonlin p gp.R_g n (flat a + y₁, v) -
      cutoffNonlin p gp.R_g n (flat a + y₂, v)‖ ≤ (gp.C₁ * gp.R_g) * ‖y₁ - y₂‖ := by
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ => hdiff w)
      (fun w _ => gp.hcut_Du n w v hv) (mem_univ (flat a + y₂)) (mem_univ (flat a + y₁))
    simpa [add_sub_add_left_eq_sub] using h
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hK : (μ p 1)⁻¹ * (gp.C₁ * gp.R_g) ≤ 1 / 2 := by
    have h := gp.hDu_small
    calc (μ p 1)⁻¹ * (gp.C₁ * gp.R_g) ≤ (μ p 1)⁻¹ * (μ p 1 / 8) := by
          gcongr; linarith
      _ = 1 / 8 := by field_simp [hμ1.ne']
      _ ≤ 1 / 2 := by norm_num
  calc ‖invLapQ p hL (Q (cutoffNonlin p gp.R_g n (flat a + y₁, v) -
          cutoffNonlin p gp.R_g n (flat a + y₂, v)))‖
      ≤ ‖invLapQ p hL‖ * ‖Q (cutoffNonlin p gp.R_g n (flat a + y₁, v) -
          cutoffNonlin p gp.R_g n (flat a + y₂, v))‖ := (invLapQ p hL).le_opNorm _
    _ ≤ (μ p 1)⁻¹ * ‖cutoffNonlin p gp.R_g n (flat a + y₁, v) -
          cutoffNonlin p gp.R_g n (flat a + y₂, v)‖ :=
        mul_le_mul (norm_invLapQ_le hL) (norm_Q_le _) (norm_nonneg _) (inv_nonneg.mpr hμ1.le)
    _ ≤ (μ p 1)⁻¹ * ((gp.C₁ * gp.R_g) * ‖y₁ - y₂‖) :=
        mul_le_mul_of_nonneg_left hcut_lip (inv_nonneg.mpr hμ1.le)
    _ = ((μ p 1)⁻¹ * (gp.C₁ * gp.R_g)) * ‖y₁ - y₂‖ := by ring
    _ ≤ (1 / 2) * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)

def statFluct (p : Model) (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (a : ℝ) (v : X) : X :=
  if hv : ‖v‖ < gp.R_g then
    (statPhi_contracting hL gp n a hv).fixedPoint (statPhi p hL gp n a v)
  else 0

theorem statFluct_eq {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    statFluct p hL gp n a v =
      -invLapQ p hL (proj n v) +
        invLapQ p hL (Q (cutoffNonlin p gp.R_g n (flat a + statFluct p hL gp n a v, v))) := by
  simp only [statFluct, hv, ↓reduceDIte]
  exact ((statPhi_contracting hL gp n a hv).fixedPoint_isFixedPt).symm

theorem statFluct_unique {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v y : X} (hv : ‖v‖ < gp.R_g)
    (hy : y = -invLapQ p hL (proj n v) +
      invLapQ p hL (Q (cutoffNonlin p gp.R_g n (flat a + y, v)))) :
    y = statFluct p hL gp n a v := by
  simp only [statFluct, hv, ↓reduceDIte]
  exact (statPhi_contracting hL gp n a hv).fixedPoint_unique hy.symm

attribute [irreducible] statFluct

theorem avg_statFluct {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    avg (statFluct p hL gp n a v) = 0 := by
  rw [statFluct_eq hL gp n a hv]
  rw [show avg (-invLapQ p hL (proj n v) +
      invLapQ p hL (Q (cutoffNonlin p gp.R_g n (flat a + statFluct p hL gp n a v, v)))) =
    avgCLM (-invLapQ p hL (proj n v) +
      invLapQ p hL (Q (cutoffNonlin p gp.R_g n (flat a + statFluct p hL gp n a v, v)))) from rfl,
    map_add, map_neg]
  change -(avg (invLapQ p hL _)) + avg (invLapQ p hL _) = 0
  rw [avg_invLapQ, avg_invLapQ]; ring

theorem proj_statFluct {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    proj n (statFluct p hL gp n a v) = statFluct p hL gp n a v := by
  have hQ_comm : ∀ w : X, proj n (Q w) = Q (proj n w) := fun w => by
    ext j; simp only [proj_apply, Q_apply]; split_ifs <;> rfl
  have hcut_p : proj n (cutoffNonlin p gp.R_g n (flat a + statFluct p hL gp n a v, v)) =
      cutoffNonlin p gp.R_g n (flat a + statFluct p hL gp n a v, v) := by
    rw [cutoffNonlin, ← projCLM_eq_proj n, map_smul, projCLM_eq_proj, proj_idem]
  rw [statFluct_eq hL gp n a hv, ← projCLM_eq_proj n, map_add, map_neg,
    projCLM_eq_proj, projCLM_eq_proj, proj_invLapQ_comm, proj_invLapQ_comm,
    proj_idem, hQ_comm, hcut_p]

theorem statFluct_flat {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a b : ℝ) (hb : |b| < gp.R_g) :
    statFluct p hL gp n a (flat b) = 0 := by
  have hv : ‖flat b‖ < gp.R_g := by simpa [norm_flat] using hb
  refine (statFluct_unique hL gp n a hv ?_).symm
  have h1 : invLapQ p hL (proj n (flat b)) = 0 := by
    ext j; simp only [invLapQ_apply, proj_apply, flat_apply, lp.coeFn_zero, Pi.zero_apply]
    by_cases hj : j = 0 <;> simp [hj]
  rw [add_zero, h1, neg_zero, zero_add, Q_cutoffNonlin_flat hL, map_zero]

theorem statFluct_lipschitz_v {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v₁ v₂ : X} (hv₁ : ‖v₁‖ < gp.R_g) (hv₂ : ‖v₂‖ < gp.R_g) :
    ‖statFluct p hL gp n a v₁ - statFluct p hL gp n a v₂‖ ≤
      2 * (μ p 1)⁻¹ * (1 + gp.C₁ * gp.R_g) * ‖v₁ - v₂‖ := by
  set y₁ := statFluct p hL gp n a v₁
  set y₂ := statFluct p hL gp n a v₂
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hdiff_eq : y₁ - y₂ =
      -invLapQ p hL (proj n (v₁ - v₂)) +
      invLapQ p hL (Q (cutoffNonlin p gp.R_g n (flat a + y₁, v₁) -
        cutoffNonlin p gp.R_g n (flat a + y₂, v₂))) := by
    have h1 := statFluct_eq hL gp n a hv₁
    have h2 := statFluct_eq hL gp n a hv₂
    have hp : proj n (v₁ - v₂) = proj n v₁ - proj n v₂ := by
      rw [← projCLM_eq_proj n, ← projCLM_eq_proj n, ← projCLM_eq_proj n, map_sub]
    have hQsub : ∀ w₁ w₂ : X, Q w₁ - Q w₂ = Q (w₁ - w₂) := fun w₁ w₂ => by
      rw [← QCLM_eq_Q, ← QCLM_eq_Q, ← QCLM_eq_Q, map_sub]
    let c₁ := cutoffNonlin p gp.R_g n (flat a + y₁, v₁)
    let c₂ := cutoffNonlin p gp.R_g n (flat a + y₂, v₂)
    have hsub : y₁ - y₂ = (-invLapQ p hL (proj n v₁) + invLapQ p hL (Q c₁)) -
        (-invLapQ p hL (proj n v₂) + invLapQ p hL (Q c₂)) := by
      change statFluct p hL gp n a v₁ - statFluct p hL gp n a v₂ = _
      rw [h1, h2]
    have halg : (-invLapQ p hL (proj n v₁) + invLapQ p hL (Q c₁)) -
        (-invLapQ p hL (proj n v₂) + invLapQ p hL (Q c₂)) =
        -(invLapQ p hL (proj n v₁) - invLapQ p hL (proj n v₂)) +
        (invLapQ p hL (Q c₁) - invLapQ p hL (Q c₂)) := by abel
    rw [hsub, halg, ← map_sub, ← hp, ← map_sub, hQsub]
  have hcut_u : ‖cutoffNonlin p gp.R_g n (flat a + y₁, v₁) -
      cutoffNonlin p gp.R_g n (flat a + y₂, v₁)‖ ≤ (gp.C₁ * gp.R_g) * ‖y₁ - y₂‖ := by
    have hdu : ∀ w : X, DifferentiableAt ℝ (fun u' => cutoffNonlin p gp.R_g n (u', v₁)) w := fun w =>
      DifferentiableAt.comp (g := cutoffNonlin p gp.R_g n) (f := fun u' => (u', v₁)) w
        (((gp.hcut_smooth n).contDiffOn_one.differentiableOn one_ne_zero (w, v₁)
          ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hv₁⟩).differentiableAt
          ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
            ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hv₁⟩))
        ((hasFDerivAt_id w).prodMk (hasFDerivAt_const v₁ w)).differentiableAt
    simpa [add_sub_add_left_eq_sub] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ => hdu w)
        (fun w _ => gp.hcut_Du n w v₁ hv₁) (mem_univ (flat a + y₂)) (mem_univ (flat a + y₁))
  have hcut_v : ‖cutoffNonlin p gp.R_g n (flat a + y₂, v₁) -
      cutoffNonlin p gp.R_g n (flat a + y₂, v₂)‖ ≤ (gp.C₁ * gp.R_g) * ‖v₁ - v₂‖ := by
    have hball : Convex ℝ (Metric.ball (0 : X) gp.R_g) := convex_ball 0 gp.R_g
    have hdv : ∀ w ∈ Metric.ball (0 : X) gp.R_g,
        DifferentiableAt ℝ (fun v' => cutoffNonlin p gp.R_g n (flat a + y₂, v')) w := fun w hw =>
      DifferentiableAt.comp (g := cutoffNonlin p gp.R_g n) (f := fun v' => (flat a + y₂, v')) w
        (((gp.hcut_smooth n).contDiffOn_one.differentiableOn one_ne_zero (flat a + y₂, w)
          ⟨trivial, hw⟩).differentiableAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, hw⟩))
        ((hasFDerivAt_const (flat a + y₂) w).prodMk (hasFDerivAt_id w)).differentiableAt
    exact hball.norm_image_sub_le_of_norm_fderiv_le hdv
      (fun w hw => gp.hcut_Dv n _ w (by simpa [Metric.mem_ball, dist_zero_right] using hw))
      (by simpa [Metric.mem_ball, dist_zero_right] using hv₂)
      (by simpa [Metric.mem_ball, dist_zero_right] using hv₁)
  have hcut_tot : ‖cutoffNonlin p gp.R_g n (flat a + y₁, v₁) -
      cutoffNonlin p gp.R_g n (flat a + y₂, v₂)‖ ≤
      (gp.C₁ * gp.R_g) * ‖y₁ - y₂‖ + (gp.C₁ * gp.R_g) * ‖v₁ - v₂‖ := by
    calc _ ≤ ‖cutoffNonlin p gp.R_g n (flat a + y₁, v₁) - cutoffNonlin p gp.R_g n (flat a + y₂, v₁)‖ +
            ‖cutoffNonlin p gp.R_g n (flat a + y₂, v₁) - cutoffNonlin p gp.R_g n (flat a + y₂, v₂)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add hcut_u hcut_v
  have h1 : ‖invLapQ p hL (proj n (v₁ - v₂))‖ ≤ (μ p 1)⁻¹ * ‖v₁ - v₂‖ :=
    ((invLapQ p hL).le_opNorm _).trans
      (mul_le_mul (norm_invLapQ_le hL) (norm_proj_le n _) (norm_nonneg _) (inv_nonneg.mpr hμ1.le))
  have h2 : ‖invLapQ p hL (Q (cutoffNonlin p gp.R_g n (flat a + y₁, v₁) -
      cutoffNonlin p gp.R_g n (flat a + y₂, v₂)))‖ ≤
      (μ p 1)⁻¹ * ((gp.C₁ * gp.R_g) * ‖y₁ - y₂‖ + (gp.C₁ * gp.R_g) * ‖v₁ - v₂‖) :=
    ((invLapQ p hL).le_opNorm _).trans
      (mul_le_mul (norm_invLapQ_le hL) ((norm_Q_le _).trans hcut_tot) (norm_nonneg _) (inv_nonneg.mpr hμ1.le))
  have hhalf : (μ p 1)⁻¹ * (gp.C₁ * gp.R_g) ≤ 1 / 2 := by
    calc (μ p 1)⁻¹ * (gp.C₁ * gp.R_g) ≤ (μ p 1)⁻¹ * (μ p 1 / 8) := by gcongr; linarith [gp.hDu_small]
      _ = 1 / 8 := by field_simp [hμ1.ne']
      _ ≤ 1 / 2 := by norm_num
  have htri : ‖y₁ - y₂‖ ≤ ‖invLapQ p hL (proj n (v₁ - v₂))‖ +
      ‖invLapQ p hL (Q (cutoffNonlin p gp.R_g n (flat a + y₁, v₁) -
        cutoffNonlin p gp.R_g n (flat a + y₂, v₂)))‖ := by
    rw [hdiff_eq]; exact (norm_add_le _ _).trans (by rw [norm_neg])
  have hmul : (μ p 1)⁻¹ * (gp.C₁ * gp.R_g) * ‖y₁ - y₂‖ ≤ (1 / 2) * ‖y₁ - y₂‖ :=
    mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)
  linarith

theorem norm_statFluct_le_Q {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    ‖statFluct p hL gp n a v‖ ≤ 2 * (μ p 1)⁻¹ * (1 + gp.C₁ * gp.R_g) * ‖Q v‖ := by
  have hav : |avg v| < gp.R_g := lt_of_le_of_lt (lp.norm_apply_le_norm (by simp) v 0) hv
  have hfb : ‖flat (avg v)‖ < gp.R_g := by simpa [norm_flat] using hav
  have h := statFluct_lipschitz_v hL gp n a hv hfb
  rw [statFluct_flat hL gp n a (avg v) hav, sub_zero] at h
  have hsub : v - flat (avg v) = Q v := by
    ext j; rw [lp.coeFn_sub, Pi.sub_apply, flat_apply, Q_apply]
    by_cases hj : j = 0 <;> simp [hj, avg]
  rwa [hsub] at h

theorem contDiffAt_statFluct_five {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    ContDiffAt ℝ 5 (fun q : ℝ × X => statFluct p hL gp n q.1 q.2) (a, v) := by
  let S : Set ((ℝ × X) × X) := (univ ×ˢ Metric.ball (0 : X) gp.R_g) ×ˢ univ
  have hS : IsOpen S := (isOpen_univ.prod Metric.isOpen_ball).prod isOpen_univ
  let Φ : (ℝ × X) × X → X := fun pvy =>
    -invLapQ p hL (projCLM n pvy.1.2) +
    invLapQ p hL (QCLM (cutoffNonlin p gp.R_g n (flatCLM pvy.1.1 + pvy.2, pvy.1.2)))
  let Ψ : (ℝ × X) × X → (ℝ × X) × X := fun pvy => (pvy.1, pvy.2 - Φ pvy)
  have hΦ_cd : ContDiffAt ℝ 5 Φ ((a, v), statFluct p hL gp n a v) := by
    have hp1 : ContDiffAt ℝ 5 (fun z : (ℝ × X) × X => -invLapQ p hL (projCLM n z.1.2))
        ((a, v), statFluct p hL gp n a v) :=
      (((-((invLapQ p hL).comp (projCLM n))).contDiff.contDiffAt.of_le le_top)).comp _
        (contDiffAt_snd.comp _ contDiffAt_fst)
    have harg : ContDiffAt ℝ 5 (fun z : (ℝ × X) × X => (flatCLM z.1.1 + z.2, z.1.2))
        ((a, v), statFluct p hL gp n a v) :=
      (((flatCLM.contDiff.contDiffAt.of_le le_top).comp _
        (contDiffAt_fst.comp _ contDiffAt_fst)).add contDiffAt_snd).prodMk
        (contDiffAt_snd.comp _ contDiffAt_fst)
    have hcut_cd : ContDiffAt ℝ 5 (cutoffNonlin p gp.R_g n)
        (flatCLM a + statFluct p hL gp n a v, v) :=
      ((gp.hcut_smooth n).1.contDiffAt
        ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
          ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩)).of_le (by norm_num)
    have hp2 : ContDiffAt ℝ 5
        (fun z : (ℝ × X) × X => invLapQ p hL (QCLM (cutoffNonlin p gp.R_g n (flatCLM z.1.1 + z.2, z.1.2))))
        ((a, v), statFluct p hL gp n a v) := by
      have hc : ContDiffAt ℝ 5 (fun z : (ℝ × X) × X => cutoffNonlin p gp.R_g n (flatCLM z.1.1 + z.2, z.1.2))
          ((a, v), statFluct p hL gp n a v) :=
        ContDiffAt.comp (g := cutoffNonlin p gp.R_g n)
          (f := fun z : (ℝ × X) × X => (flatCLM z.1.1 + z.2, z.1.2))
          ((a, v), statFluct p hL gp n a v) hcut_cd harg
      exact (((invLapQ p hL).comp QCLM).contDiff.contDiffAt.of_le le_top).comp
        ((a, v), statFluct p hL gp n a v) hc
    exact hp1.add hp2
  have hΨ_cd : ContDiffAt ℝ 5 Ψ ((a, v), statFluct p hL gp n a v) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub hΦ_cd)
  set y₀ := statFluct p hL gp n a v
  set z₀ : (ℝ × X) × X := ((a, v), y₀)
  have hΦ_d := (hΦ_cd.differentiableAt (by norm_num)).hasFDerivAt
  let Dq : (ℝ × X) →L[ℝ] X := (fderiv ℝ Φ z₀).comp (ContinuousLinearMap.inl ℝ (ℝ × X) X)
  let Dy : X →L[ℝ] X := (fderiv ℝ Φ z₀).comp (ContinuousLinearMap.inr ℝ (ℝ × X) X)
  have hDy_le : ‖Dy‖ ≤ 1 / 2 := by
    have hlip : ∀ h : X, ‖Φ ((a, v), y₀ + h) - Φ ((a, v), y₀)‖ ≤ (1 / 2) * ‖h‖ := fun h => by
      have hc := (statPhi_contracting hL gp n a hv).2
      have h1 := hc.dist_le_mul (y₀ + h) y₀
      simpa only [Φ, statPhi, projCLM_eq_proj, QCLM_eq_Q, flatCLM_apply, dist_eq_norm,
        add_sub_cancel_left, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using h1
    have hd_y : HasFDerivAt (fun y : X => Φ ((a, v), y)) Dy y₀ :=
      hΦ_d.comp y₀ ((hasFDerivAt_const (a, v) y₀).prodMk (hasFDerivAt_id y₀))
    exact opNorm_fderiv_le_of_lip (by norm_num) hd_y hlip
  obtain ⟨eY, heY, _⟩ := oneSubCLE Dy hDy_le
  let E_clm : ((ℝ × X) × X) →L[ℝ] ((ℝ × X) × X) :=
    (ContinuousLinearMap.fst ℝ (ℝ × X) X).prod
      ((eY.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (ℝ × X) X)) -
       (Dq.comp (ContinuousLinearMap.fst ℝ (ℝ × X) X)))
  let E : ((ℝ × X) × X) ≃L[ℝ] ((ℝ × X) × X) :=
    { toLinearMap := E_clm.toLinearMap
      invFun := fun w => (w.1, eY.symm (w.2 + Dq w.1))
      left_inv := fun z => Prod.ext rfl (by
        change eY.symm (eY z.2 - Dq z.1 + Dq z.1) = z.2
        rw [sub_add_cancel, eY.symm_apply_apply])
      right_inv := fun w => Prod.ext rfl (by
        change eY (eY.symm (w.2 + Dq w.1)) - Dq w.1 = w.2
        rw [eY.apply_symm_apply, add_sub_cancel_right])
      continuous_toFun := E_clm.continuous
      continuous_invFun := continuous_fst.prodMk (eY.symm.continuous.comp (continuous_snd.add (Dq.continuous.comp continuous_fst))) }
  have hΨ_d : HasFDerivAt Ψ (E : ((ℝ × X) × X) →L[ℝ] ((ℝ × X) × X)) z₀ := by
    refine (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub hΦ_d)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dq, dy⟩ => Prod.ext rfl ?_
    change dy - fderiv ℝ Φ z₀ (dq, dy) = eY dy - Dq dq
    have hsp : (dq, dy) = (dq, 0) + (0, dy) := by ext <;> simp
    rw [hsp, map_add]
    have h1 : (1 - Dy) dy = dy - Dy dy := rfl
    rw [← heY] at h1
    have h1' : eY dy = dy - Dy dy := h1
    change dy - (Dq dq + Dy dy) = eY dy - Dq dq
    rw [h1']; abel
  have hloc := hΨ_cd.to_localInverse hΨ_d (by norm_num)
  have hΨ_z0 : Ψ z₀ = ((a, v), 0) := Prod.ext rfl (by
    change y₀ - Φ z₀ = 0
    simp only [Φ, projCLM_eq_proj, QCLM_eq_Q, flatCLM_apply]
    rw [sub_eq_zero]; exact statFluct_eq hL gp n a hv)
  rw [hΨ_z0] at hloc
  have hcomp_cd : ContDiffAt ℝ 5
      (fun q : ℝ × X => (hΨ_cd.localInverse hΨ_d (by norm_num) (q, 0)).2) (a, v) :=
    (contDiffAt_snd).comp (a, v) (hloc.comp (a, v) (contDiffAt_id.prodMk contDiffAt_const))
  refine hcomp_cd.congr_of_eventuallyEq ?_
  have hright := (hΨ_cd.hasStrictFDerivAt hΨ_d (by norm_num)).eventually_right_inverse
  have hball : ∀ᶠ q : ℝ × X in 𝓝 (a, v), q.2 ∈ Metric.ball (0 : X) gp.R_g :=
    (continuous_snd.continuousAt).eventually (Metric.isOpen_ball.mem_nhds
      (by simpa [Metric.mem_ball, dist_zero_right] using hv))
  have hmap : ∀ᶠ q : ℝ × X in 𝓝 (a, v),
      Ψ (hΨ_cd.localInverse hΨ_d (by norm_num) (q, 0)) = (q, 0) :=
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
      (by simpa [hΨ_z0] using hright))
  filter_upwards [hball, hmap] with q hq hm
  have hq' : ‖q.2‖ < gp.R_g := by simpa [Metric.mem_ball, dist_zero_right] using hq
  set w := hΨ_cd.localInverse hΨ_d (by norm_num) (q, 0)
  have h1 : w.1 = q := congrArg Prod.fst hm
  have h2 : w.2 - Φ w = 0 := congrArg Prod.snd hm
  have hfix : w.2 = -invLapQ p hL (proj n q.2) +
      invLapQ p hL (Q (cutoffNonlin p gp.R_g n (flat q.1 + w.2, q.2))) := by
    have : w.2 = Φ (q, w.2) := by
      have hw : w = (q, w.2) := Prod.ext h1 rfl
      rw [← hw]; exact sub_eq_zero.mp h2
    simpa only [Φ, projCLM_eq_proj, QCLM_eq_Q, flatCLM_apply] using this
  exact (statFluct_unique hL gp n q.1 hq' hfix).symm

/-! ### 3. Static residual `statRes` and rank-uniform bounds -/

def statRes (p : Model) (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (a : ℝ) (v : X) : ℝ :=
  avg (F p n 0 (flat a + statFluct p hL gp n a v) v)

theorem statRes_flat {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a b : ℝ} (ha : |a| < gp.A_g) (hb : |b| < gp.V_g) :
    statRes p hL gp n a (flat b) = p.f (a, b, 0) := by
  have hv : ‖flat b‖ < gp.R_g := lt_of_lt_of_le (by simpa [norm_flat] using hb) gp.hV_le_R
  have hsf : statFluct p hL gp n a (flat b) = 0 := statFluct_flat hL gp n a b (lt_of_lt_of_le hb gp.hV_le_R)
  have hs := gp.hsafe (flat a) (flat b) (by rw [norm_flat]; linarith [gp.hA_eq, gp.hR_pos]) hv
  rw [statRes, hsf, add_zero]
  change (proj n (bundle (pointwise p p.f 0 (flat a) (flat b)))) 0 = p.f (a, b, 0)
  rw [proj_apply, ite_eq_left (Nat.eq_zero_or_pos n), bundle_apply_of_mem hs.2.1 0]
  unfold pointwise analysis
  simp_rw [value_flat]
  have hm0 : ∀ x, mode p 0 x = 1 := fun x => by simp [mode]
  simp_rw [hm0, mul_one, q_zero, Real.sqrt_one, one_mul, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hL.ne']; ring

theorem speed_eq_zero_iff_statRes_eq_zero {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (g : Chart) (hg : g.fluct = graphFluct p hL gp n)
    {a : ℝ} (ha : |a| < gp.A_g) {v : X} (hv : ‖v‖ < gp.V_g) :
    speed p n g a v = 0 ↔ statRes p hL gp n a v = 0 := by
  have hvR : ‖v‖ < gp.R_g := lt_of_lt_of_le hv gp.hV_le_R
  have hU : g.U a v = graphU p hL gp n a v := by simp [Chart.U, graphU, hg]
  have hinv := invariantAt_of_fluct_eq hL gp n g hg ha hv
  constructor
  · intro hsp
    have hlap : lap p (graphU p hL gp n a v) (-F p n 0 (graphU p hL gp n a v) v) := by
      have hl := hinv.2.2.2.2.2
      rw [hU] at hl
      have hsp' : avg (F p n 0 (graphU p hL gp n a v) v) = 0 := by simpa [speed, hU] using hsp
      simpa [hsp'] using hl
    have hy_eq : graphFluct p hL gp n a v = statFluct p hL gp n a v := by
      refine statFluct_unique hL gp n a hvR ?_
      have hlap_y : lap p (graphFluct p hL gp n a v) (-F p n 0 (graphU p hL gp n a v) v) := fun j => by
        have := hlap j
        simp only [graphU, lp.coeFn_add, Pi.add_apply, flat_apply] at this
        by_cases hj : j = 0
        · subst hj; simp only [mu_zero, neg_zero, zero_mul] at this ⊢; exact this
        · simp only [hj, ↓reduceIte, zero_add] at this ⊢; exact this
      have hy0 := eq_invLapQ_of_lap hL (avg_graphFluct hL gp n a hvR) hlap_y
      have hu_le : ‖graphU p hL gp n a v‖ ≤ gp.R_g :=
        (norm_graphU_lt hL gp n ha hv).le.trans (by linarith [gp.hR_pos])
      rw [show flat a + graphFluct p hL gp n a v = graphU p hL gp n a v from rfl,
        gp.hcut_eq n _ _ hu_le hvR]
      have hsplit : invLapQ p hL (Q (F p n 0 (graphU p hL gp n a v) v + proj n v)) =
          invLapQ p hL (F p n 0 (graphU p hL gp n a v) v) + invLapQ p hL (proj n v) := by
        rw [← QCLM_eq_Q, map_add, QCLM_eq_Q, QCLM_eq_Q, map_add, invLapQ_Q, invLapQ_Q]
      rw [hsplit]
      conv_lhs => rw [hy0]
      rw [map_neg, neg_neg]; abel
    rw [statRes, ← hy_eq, show flat a + graphFluct p hL gp n a v = graphU p hL gp n a v from rfl]
    simpa [speed, hU] using hsp
  · intro hres
    set u := flat a + statFluct p hL gp n a v
    have hV_ctrl := gp.hV_le_ctrl
    have hst_bd : ‖statFluct p hL gp n a v‖ ≤ gp.R_g / 2 := by
      have h1 := norm_statFluct_le_Q hL gp n a hvR
      have hQ : ‖Q v‖ ≤ ‖v‖ := norm_Q_le v
      have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
      have hCv_ge : 2 * (μ p 1)⁻¹ ≤ gp.C_v := by
        rw [gp.hC_v_eq]
        have hmx := le_max_right (1 + gp.ηmax⁻¹) (μ p 1)⁻¹
        have h0 : 0 ≤ max gp.η₀⁻¹ (μ p 1 - gp.ηmax)⁻¹ * gp.C₁ * gp.R_g := by
          have hη0 := gp.hη₀_pos
          exact mul_nonneg (mul_nonneg (le_trans (inv_nonneg.mpr hη0.le) (le_max_left _ _)) gp.hC₁_pos.le) gp.hR_pos.le
        linarith
      have hcoef : 2 * (μ p 1)⁻¹ * (1 + gp.C₁ * gp.R_g) ≤ 2 * (gp.C_v + 1) := by
        have hdu : gp.C₁ * gp.R_g ≤ μ p 1 / 8 := by linarith [gp.hDu_small]
        have hprod : 2 * (μ p 1)⁻¹ * (gp.C₁ * gp.R_g) ≤ 1 / 4 := by
          calc _ ≤ 2 * (μ p 1)⁻¹ * (μ p 1 / 8) := by gcongr
            _ = 1 / 4 := by field_simp [hμ1.ne']; ring
        have hexp : 2 * (μ p 1)⁻¹ * (1 + gp.C₁ * gp.R_g) =
            2 * (μ p 1)⁻¹ + 2 * (μ p 1)⁻¹ * (gp.C₁ * gp.R_g) := by ring
        linarith [gp.hC_v_pos]
      have hpos : 0 < gp.C_v + 1 := by linarith [gp.hC_v_pos]
      calc ‖statFluct p hL gp n a v‖
          ≤ (2 * (gp.C_v + 1)) * ‖v‖ := h1.trans (mul_le_mul hcoef hQ (norm_nonneg _) (by positivity))
        _ ≤ (2 * (gp.C_v + 1)) * (gp.R_g / (4 * (gp.C_v + 1))) := by gcongr; exact hv.le.trans hV_ctrl
        _ = gp.R_g / 2 := by field_simp [hpos.ne']; ring
    have hu_le : ‖u‖ ≤ gp.R_g := by
      calc ‖u‖ ≤ ‖flat a‖ + ‖statFluct p hL gp n a v‖ := norm_add_le _ _
        _ = |a| + ‖statFluct p hL gp n a v‖ := by rw [norm_flat]
        _ ≤ gp.R_g / 4 + gp.R_g / 2 := by linarith [gp.hA_eq]
        _ ≤ gp.R_g := by linarith [gp.hR_pos]
    have havg_u : avg u = a := by
      change (flat a + statFluct p hL gp n a v) 0 = a
      rw [lp.coeFn_add, Pi.add_apply, flat_apply, ite_eq_left rfl,
        show statFluct p hL gp n a v 0 = 0 from avg_statFluct hL gp n a hvR, add_zero]
    have hproj_u : proj n u = u := by
      rw [← projCLM_eq_proj n, map_add, projCLM_eq_proj, projCLM_eq_proj, proj_statFluct hL gp n a hvR]
      congr 1; ext j; simp only [proj_apply, flat_apply]; by_cases hj : j = 0 <;> simp [hj]
    have hlap_u : lap p u (-F p n 0 u v) := by
      have hst := statFluct_eq hL gp n a hvR
      rw [gp.hcut_eq n u v hu_le hvR] at hst
      intro j
      have hQj : statFluct p hL gp n a v j =
          (-invLapQ p hL (proj n v) + invLapQ p hL (Q (F p n 0 u v + proj n v))) j :=
        congrArg (fun x : X => x j) hst
      by_cases hj : j = 0
      · subst hj; simp only [mu_zero, neg_zero, zero_mul, lp.coeFn_neg, Pi.neg_apply]
        have : F p n 0 u v 0 = 0 := hres; linarith
      · have hμ : μ p j ≠ 0 := (mu_pos hL (Nat.pos_of_ne_zero hj)).ne'
        simp only [u, lp.coeFn_add, lp.coeFn_neg, Pi.add_apply, Pi.neg_apply, flat_apply, hj,
          ↓reduceIte, zero_add, hQj, invLapQ_apply, Q_apply]
        field_simp [hμ]; ring
    have heq := eq_graphU_of_equil hL gp n hu_le hvR havg_u hproj_u hlap_u
    rw [speed, hU, ← heq]; exact hres

end FoldExit.Geometry
