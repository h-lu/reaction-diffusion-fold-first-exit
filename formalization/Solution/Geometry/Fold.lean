module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.Bridge
public import Solution.Geometry.Graph
public import Solution.Geometry.GraphInvariance
public import Solution.Geometry.FoldStatic
public import Solution.Geometry.FoldBounds
public import Solution.Geometry.FoldChart

public section

/-! # Critical Fold Spectrum, Intrinsic Coefficients, and Root Isolation (Lemma 3.2, Part IV)

Establishes rank-uniformly (`n : ℕ`, including PDE `n = 0`):
- `avg_phi_eq_one`, `proj_phi_eq`, `deriv_speed_critical_eq_zero`, `eigen_zero_phi`
- `norm_Q_phi_le`, `eigen_zero_simple`
- `eigen_spectral_gap` (`l ≤ -(μ p 1 / 2)` via `L²` self-adjointness and Rayleigh quotient)
- `Av_intrinsic`, `kappa_intrinsic`, `speed_pos_Ioc`, `roots_unique`
-/

noncomputable section
open Filter Topology Set
open scoped Classical ContDiff NNReal

namespace FoldExit.Geometry

open FoldExit.Spectral FoldExit.PDE

/-! ### 1. `L²` inner product, Dirichlet form, and `D_u F` quadratic bound -/

private def L2Inner (p : Model) (u v : X) : ℝ := ∑' j : ℕ, coef p u j * coef p v j

private def L2NormSq (p : Model) (u : X) : ℝ := ∑' j : ℕ, (coef p u j) ^ 2

private lemma coef_sq_le_sq (p : Model) (u : X) (j : ℕ) : (coef p u j) ^ 2 ≤ (u j) ^ 2 := by
  unfold coef; rw [div_pow, Real.sq_sqrt (q_pos p j).le]
  exact div_le_self (sq_nonneg _) (q_ge_one p j)

private lemma summable_coef_sq (p : Model) (u : X) : Summable fun j : ℕ => (coef p u j) ^ 2 :=
  (summable_sq u).of_nonneg_of_le (fun _ => sq_nonneg _) (coef_sq_le_sq p u)

private lemma summable_coef_mul (p : Model) (u v : X) :
    Summable fun j : ℕ => coef p u j * coef p v j := by
  refine ((summable_coef_sq p u).add (summable_coef_sq p v)).of_norm_bounded fun j => ?_
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|coef p u j| - |coef p v j|), sq_abs (coef p u j), sq_abs (coef p v j)]

private lemma L2NormSq_nonneg (p : Model) (u : X) : 0 ≤ L2NormSq p u :=
  tsum_nonneg fun _ => sq_nonneg _

private lemma L2Inner_self (p : Model) (u : X) : L2Inner p u u = L2NormSq p u :=
  tsum_congr fun _ => (sq (coef p u _)).symm

private lemma L2Inner_comm (p : Model) (u v : X) : L2Inner p u v = L2Inner p v u :=
  tsum_congr fun _ => mul_comm _ _

private lemma L2Inner_add_left (p : Model) (u₁ u₂ v : X) :
    L2Inner p (u₁ + u₂) v = L2Inner p u₁ v + L2Inner p u₂ v := by
  have heq : (fun j => coef p (u₁ + u₂) j * coef p v j) =
      fun j => coef p u₁ j * coef p v j + coef p u₂ j * coef p v j := funext fun j => by
    unfold coef; rw [lp.coeFn_add, Pi.add_apply]; ring
  rw [L2Inner, heq, (summable_coef_mul p u₁ v).tsum_add (summable_coef_mul p u₂ v)]; rfl

private lemma L2Inner_smul_left (p : Model) (c : ℝ) (u v : X) :
    L2Inner p (c • u) v = c * L2Inner p u v := by
  have heq : (fun j => coef p (c • u) j * coef p v j) =
      fun j => c * (coef p u j * coef p v j) := funext fun j => by
    unfold coef; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [L2Inner, heq, tsum_mul_left]; rfl

private lemma L2Inner_sub_left (p : Model) (u₁ u₂ v : X) :
    L2Inner p (u₁ - u₂) v = L2Inner p u₁ v - L2Inner p u₂ v := by
  rw [sub_eq_add_neg, L2Inner_add_left, show -u₂ = (-1 : ℝ) • u₂ by simp, L2Inner_smul_left]; ring

private lemma L2NormSq_le_norm_sq (p : Model) (u : X) : L2NormSq p u ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq_tsum]
  exact (summable_coef_sq p u).tsum_le_tsum (coef_sq_le_sq p u) (summable_sq u)

private lemma L2NormSq_pos_of_ne_zero {p : Model} {u : X} (hu : u ≠ 0) : 0 < L2NormSq p u := by
  have hex : ∃ j : ℕ, u j ≠ 0 := by
    by_contra h; push Not at h; exact hu (by ext j; exact h j)
  obtain ⟨j, hj⟩ := hex
  have hpos : 0 < (coef p u j) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero hj (Real.sqrt_pos.mpr (q_pos p j)).ne')
  exact lt_of_lt_of_le hpos ((summable_coef_sq p u).le_tsum j (fun _ _ => sq_nonneg _))

private lemma L2Inner_cauchy_schwarz (p : Model) (u v : X) :
    |L2Inner p u v| ≤ Real.sqrt (L2NormSq p u) * Real.sqrt (L2NormSq p v) := by
  have hquad : ∀ t : ℝ, 0 ≤ L2NormSq p u + 2 * t * L2Inner p u v + t ^ 2 * L2NormSq p v := fun t => by
    have h0 := L2NormSq_nonneg p (u + t • v)
    rw [← L2Inner_self] at h0
    rw [L2Inner_add_left, L2Inner_smul_left, L2Inner_comm p u (u + t • v),
      L2Inner_add_left, L2Inner_smul_left, L2Inner_comm p v (u + t • v),
      L2Inner_add_left, L2Inner_smul_left, L2Inner_self, L2Inner_self, L2Inner_comm p v u] at h0
    linarith
  have hsq : (L2Inner p u v) ^ 2 ≤ L2NormSq p u * L2NormSq p v := by
    by_cases hv : L2NormSq p v = 0
    · have hlin : ∀ t : ℝ, 0 ≤ L2NormSq p u + 2 * t * L2Inner p u v := fun t => by
        have := hquad t; rw [hv, mul_zero, add_zero] at this; exact this
      have hb : L2Inner p u v = 0 := by
        by_contra hne
        have := hlin (-(L2NormSq p u + 1) / (2 * L2Inner p u v))
        have hcalc : 2 * (-(L2NormSq p u + 1) / (2 * L2Inner p u v)) * L2Inner p u v =
            -(L2NormSq p u + 1) := by field_simp [hne]
        rw [hcalc] at this; linarith
      rw [hb, hv]; simp
    · have hv_pos : 0 < L2NormSq p v := lt_of_le_of_ne (L2NormSq_nonneg p v) (Ne.symm hv)
      have h := hquad (-L2Inner p u v / L2NormSq p v)
      have hmul := mul_le_mul_of_nonneg_right h hv_pos.le
      have hcalc : (L2NormSq p u + 2 * (-L2Inner p u v / L2NormSq p v) * L2Inner p u v +
          (-L2Inner p u v / L2NormSq p v) ^ 2 * L2NormSq p v) * L2NormSq p v =
          L2NormSq p u * L2NormSq p v - (L2Inner p u v) ^ 2 := by
        field_simp [hv]; ring
      rw [zero_mul, hcalc] at hmul; linarith
  rw [← Real.sqrt_mul (L2NormSq_nonneg p u), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private lemma L2Inner_split (p : Model) (u v : X) :
    L2Inner p u v = avg u * avg v + L2Inner p (Q u) (Q v) := by
  have hQ_zero : ∀ w : X, coef p (Q w) 0 = 0 := fun w => by simp [coef, Q_apply]
  have hQ_succ : ∀ (w : X) (j : ℕ), coef p (Q w) (j + 1) = coef p w (j + 1) := fun w j => by
    simp [coef, Q_apply]
  have hq0 : q p 0 = 1 := by simp [q, mu_zero]
  rw [L2Inner, (summable_coef_mul p u v).tsum_eq_zero_add,
    L2Inner, (summable_coef_mul p (Q u) (Q v)).tsum_eq_zero_add, hQ_zero u, zero_mul, zero_add]
  have htail : ∑' b : ℕ, coef p u (b + 1) * coef p v (b + 1) =
      ∑' b : ℕ, coef p (Q u) (b + 1) * coef p (Q v) (b + 1) :=
    tsum_congr fun b => by rw [hQ_succ u b, hQ_succ v b]
  rw [htail]
  simp only [coef, hq0, Real.sqrt_one, div_one, avg]

private lemma L2NormSq_split (p : Model) (u : X) :
    L2NormSq p u = (avg u) ^ 2 + L2NormSq p (Q u) := by
  rw [← L2Inner_self, L2Inner_split, ← sq, L2Inner_self]

private lemma L2Inner_lap_symm {p : Model} {u d₁ v d₂ : X}
    (h1 : lap p u d₁) (h2 : lap p v d₂) :
    L2Inner p d₁ v = L2Inner p u d₂ :=
  tsum_congr fun j => by unfold coef; rw [h1 j, h2 j]; ring

private lemma L2Inner_lap_self_le {p : Model} (_hL : 0 < p.L) {u d : X}
    (hd : lap p u d) :
    L2Inner p d u ≤ -(μ p 1 * L2NormSq p (Q u)) := by
  have hs1 : Summable fun j : ℕ => coef p d j * coef p u j := summable_coef_mul p d u
  have hs2 : Summable fun j : ℕ => -(μ p 1 * (coef p (Q u) j) ^ 2) :=
    ((summable_coef_sq p (Q u)).mul_left (μ p 1)).neg
  calc L2Inner p d u
      = ∑' j : ℕ, coef p d j * coef p u j := rfl
    _ ≤ ∑' j : ℕ, -(μ p 1 * (coef p (Q u) j) ^ 2) := hs1.tsum_le_tsum (fun j => by
        by_cases hj : j = 0
        · subst hj; unfold coef; rw [hd 0, mu_zero, Q_apply]; simp
        · have hQ : coef p (Q u) j = coef p u j := by simp [coef, Q_apply, hj]
          have hμ : μ p 1 ≤ μ p j := mu_mono p (Nat.one_le_iff_ne_zero.mpr hj)
          have hpt : coef p d j * coef p u j = -(μ p j * (coef p u j) ^ 2) := by
            unfold coef; rw [hd j]; ring
          rw [hpt, hQ]; nlinarith [sq_nonneg (coef p u j)]) hs2
    _ = -(μ p 1 * L2NormSq p (Q u)) := by rw [tsum_neg, tsum_mul_left]; rfl

private def L2InnerCLM (p : Model) (y : X) : X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w => L2Inner p w y
      map_add' := fun u₁ u₂ => L2Inner_add_left p u₁ u₂ y
      map_smul' := fun c u => by simpa [smul_eq_mul] using L2Inner_smul_left p c u y }
    ‖y‖
    (fun w => by
      have h1 : Real.sqrt (L2NormSq p w) ≤ ‖w‖ :=
        (Real.sqrt_le_sqrt (L2NormSq_le_norm_sq p w)).trans_eq (Real.sqrt_sq (norm_nonneg w))
      have h2 : Real.sqrt (L2NormSq p y) ≤ ‖y‖ :=
        (Real.sqrt_le_sqrt (L2NormSq_le_norm_sq p y)).trans_eq (Real.sqrt_sq (norm_nonneg y))
      calc |L2Inner p w y| ≤ Real.sqrt (L2NormSq p w) * Real.sqrt (L2NormSq p y) :=
            L2Inner_cauchy_schwarz p w y
        _ ≤ ‖w‖ * ‖y‖ := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg w)
        _ = ‖y‖ * ‖w‖ := mul_comm _ _)

private lemma comp_hd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {g' : E →L[ℝ] F} {f : ℝ → E} {f' : E} {t : ℝ}
    (hg : HasFDerivAt g g' (f t)) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => g (f s)) (g' f') t := hg.comp_hasDerivAt t hf

private lemma L2Inner_fderiv_F_u_le {p : Model} (hL : 0 < p.L) {n : ℕ}
    {u v y : X} {M : ℝ} (hs : safe p 0 u v) (hproj : proj n y = y) (hM : 0 ≤ M)
    (hd1 : ∀ x ∈ domK p, |fderiv ℝ p.f (value p u x, value p v x, 0) (1, 0, 0)| ≤ M) :
    |L2Inner p (fderiv ℝ (fun u' => F p n 0 u' v) u y) y| ≤ M * L2NormSq p y := by
  let φ : ℝ → ℝ := fun t => L2Inner p (F p n 0 (u + t • y) v) y
  have hF_d : DifferentiableAt ℝ (fun u' => F p n 0 u' v) u :=
    (ContDiffAt.comp (g := fun q : ℝ × X × X => F p n q.1 q.2.1 q.2.2)
      (f := fun u' : X => ((0 : ℝ), (u', v))) u (contDiffAt_F hL n hs)
      ((contDiffAt_const (c := (0 : ℝ))).prodMk (contDiffAt_id.prodMk (contDiffAt_const (c := v))))).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => u + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add u
  have hφ_d : HasDerivAt φ (L2Inner p (fderiv ℝ (fun u' => F p n 0 u' v) u y) y) 0 := by
    have hF' : HasFDerivAt (fun u' => F p n 0 u' v) (fderiv ℝ (fun u' => F p n 0 u' v) u) (u + (0 : ℝ) • y) := by
      simpa using hF_d.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => F p n 0 (u + t • y) v)
        (fderiv ℝ (fun u' => F p n 0 u' v) u y) 0 :=
      comp_hd (g := fun u' => F p n 0 u' v) hF' hline
    exact comp_hd (g := L2InnerCLM p y) (L2InnerCLM p y).hasFDerivAt h1
  refine le_of_forall_pos_le_add fun ε₀ hε₀ => ?_
  let ε := ε₀ / (L2NormSq p y + 1)
  have hε : 0 < ε := div_pos hε₀ (by linarith [L2NormSq_nonneg p y])
  let γ : ℝ × ℝ → ℝ × ℝ × ℝ := fun tx => (value p u tx.2 + tx.1 * value p y tx.2, value p v tx.2, 0)
  have hγ_cont : Continuous γ :=
    ((continuous_value hL u).comp continuous_snd |>.add
      (continuous_fst.mul ((continuous_value hL y).comp continuous_snd))).prodMk
      (((continuous_value hL v).comp continuous_snd).prodMk continuous_const)
  have hU_open : IsOpen {tx : ℝ × ℝ | ContDiffAt ℝ 1 p.H (γ tx) ∧
      |fderiv ℝ p.f (γ tx) (1, 0, 0)| < M + ε} := by
    rw [isOpen_iff_mem_nhds]; intro tx ⟨hH1, hlt⟩
    have hf_cd : ContDiffAt ℝ 1 p.f (γ tx) := contDiffAt_f_reaction_nat hH1
    have hH2_ev : ∀ᶠ z in 𝓝 (γ tx), ContDiffAt ℝ 1 p.H z := hH1.eventually (by norm_num)
    have hf_ev : ∀ᶠ z in 𝓝 (γ tx), |fderiv ℝ p.f z (1, 0, 0)| < M + ε := by
      have hcd1 : ContDiffAt ℝ 0 (fun z => fderiv ℝ p.f z (1, 0, 0)) (γ tx) :=
        (hf_cd.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply contDiffAt_const
      exact (continuous_abs.continuousAt.comp hcd1.continuousAt).eventually (gt_mem_nhds hlt)
    exact hγ_cont.continuousAt.eventually (hH2_ev.and hf_ev)
  have hsub : ({(0 : ℝ)} : Set ℝ) ×ˢ domK p ⊆ {tx : ℝ × ℝ | ContDiffAt ℝ 1 p.H (γ tx) ∧
      |fderiv ℝ p.f (γ tx) (1, 0, 0)| < M + ε} := fun ⟨t, x⟩ ⟨ht, hx⟩ => by
    rw [mem_singleton_iff] at ht; subst ht
    change ContDiffAt ℝ 1 p.H (γ (0, x)) ∧ |fderiv ℝ p.f (γ (0, x)) (1, 0, 0)| < M + ε
    have hγ0 : γ (0, x) = (value p u x, value p v x, 0) := by simp [γ]
    rw [hγ0]; exact ⟨(hs.1 x hx).1.of_le (by simp), lt_of_le_of_lt (hd1 x hx) (by linarith)⟩
  obtain ⟨U, V, hUo, _, h0U, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hU_open hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hUo.mem_nhds (h0U (mem_singleton 0)))
  have hcont_fn : ∀ w : X, (∀ x ∈ domK p, ContDiffAt ℝ 1 p.H (value p w x, value p v x, 0)) →
      ContinuousOn (fun x => p.f (value p w x, value p v x, 0)) (domK p) := fun w hw x hx =>
    (ContinuousAt.comp (g := p.f) (f := fun s => (value p w s, value p v s, (0 : ℝ)))
      (contDiffAt_f_reaction_nat (hw x hx)).continuousAt
      (((continuous_value hL w).prodMk ((continuous_value hL v).prodMk continuous_const)).continuousAt)).continuousWithinAt
  have hinner_eq : ∀ w : X, (∀ x ∈ domK p, ContDiffAt ℝ 1 p.H (value p w x, value p v x, 0)) →
      L2Inner p (F p n 0 w v) y =
        (∫ x in -(p.L / 2)..(p.L / 2), p.f (value p w x, value p v x, 0) * value p y x) / p.L :=
    fun w hw => by
      have hpj : L2Inner p (F p n 0 w v) y = L2Inner p (bundle (pointwise p p.f 0 w v)) y :=
        tsum_congr fun j => by
          by_cases h : n = 0 ∨ j < n
          · simp [F, coef, proj_apply, h]
          · have hy0 : y j = 0 := by rw [← hproj, proj_apply, ite_eq_right h]
            simp [coef, hy0]
      rw [hpj, L2Inner, tsum_coef_mul_eq_integral hL]
      have hmem : Memℓp (pointwise p p.f 0 w v) 2 :=
        (pointwise_eq_reconCLM hL fun x hx => contDiffAt_f_reaction_nat (hw x hx)).1
      have hval := value_analysis_eq hL (hcont_fn w hw) hmem
      congr 1; refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by linarith)] at hx
      change value p (bundle (analysis p fun s => p.f (value p w s, value p v s, 0))) x * value p y x = _
      rw [hval x hx]
  have hslope_bd : ∀ t ∈ Ioo 0 δ, |t⁻¹ * (φ t - φ 0)| ≤ (M + ε) * L2NormSq p y := fun t ht => by
    have htb : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
    have hH_t : ∀ x ∈ domK p, ContDiffAt ℝ 1 p.H (value p (u + t • y) x, value p v x, 0) := fun x hx => by
      have hv_eq : value p (u + t • y) x = value p u x + t * value p y x := by rw [value_add hL, value_smul]
      have hmem_UV : (t, x) ∈ U ×ˢ V := ⟨hball t htb, hKV hx⟩
      have htx : ContDiffAt ℝ 1 p.H (γ (t, x)) := (hUV hmem_UV).1
      rw [hv_eq]; exact htx
    have hH_0 : ∀ x ∈ domK p, ContDiffAt ℝ 1 p.H (value p u x, value p v x, 0) :=
      fun x hx => (hs.1 x hx).1.of_le (by simp)
    have hcont_t : ContinuousOn (fun x => p.f (value p (u + t • y) x, value p v x, 0) * value p y x) (domK p) :=
      (hcont_fn (u + t • y) hH_t).mul (continuous_value hL y).continuousOn
    have hcont_0 : ContinuousOn (fun x => p.f (value p u x, value p v x, 0) * value p y x) (domK p) :=
      (hcont_fn u hH_0).mul (continuous_value hL y).continuousOn
    have hφ_diff : φ t - φ 0 =
        (∫ x in -(p.L / 2)..(p.L / 2),
          (p.f (value p u x + t * value p y x, value p v x, 0) - p.f (value p u x, value p v x, 0)) *
            value p y x) / p.L := by
      change L2Inner p (F p n 0 (u + t • y) v) y - L2Inner p (F p n 0 (u + (0 : ℝ) • y) v) y = _
      rw [zero_smul, add_zero, hinner_eq _ hH_t, hinner_eq _ hH_0, ← sub_div,
        ← intervalIntegral.integral_sub
          (hcont_t.intervalIntegrable_of_Icc (by linarith))
          (hcont_0.intervalIntegrable_of_Icc (by linarith))]
      congr 1; refine intervalIntegral.integral_congr fun x _ => ?_
      rw [value_add hL, value_smul]; ring
    have hpt_bd : ∀ x ∈ domK p,
        |(p.f (value p u x + t * value p y x, value p v x, 0) - p.f (value p u x, value p v x, 0)) *
          value p y x| ≤ (M + ε) * t * (value p y x) ^ 2 := fun x hx => by
      let ψ : ℝ → ℝ := fun s => p.f (value p u x + s * value p y x, value p v x, 0)
      have hψ_d : ∀ s ∈ Icc 0 t, HasDerivAt ψ
          (fderiv ℝ p.f (γ (s, x)) (1, 0, 0) * value p y x) s := fun s hs_m => by
        have hs_b : s ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs_m.1]; linarith [hs_m.2, ht.2]
        have hf_d := (contDiffAt_f_reaction_nat
          (hUV (show (s, x) ∈ U ×ˢ V from ⟨hball s hs_b, hKV hx⟩)).1).differentiableAt (by norm_num)
        have hlin : HasDerivAt (fun r : ℝ => (value p u x + r * value p y x, value p v x, (0 : ℝ)))
            (value p y x, 0, 0) s :=
          (((hasDerivAt_id s).mul_const (value p y x)).const_add (value p u x) |>.congr_deriv (one_mul _)).prodMk
            ((hasDerivAt_const s (value p v x)).prodMk (hasDerivAt_const s (0 : ℝ)))
        have hsp : (value p y x, (0 : ℝ), (0 : ℝ)) = value p y x • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
          ext <;> simp
        exact (hf_d.hasFDerivAt.comp_hasDerivAt s hlin).congr_deriv (by
          rw [hsp, map_smul, smul_eq_mul, mul_comm])
      have hmv := (convex_Icc 0 t).norm_image_sub_le_of_norm_deriv_le
        (fun s hs_m => (hψ_d s hs_m).differentiableAt)
        (fun s hs_m => by
          have hs_b : s ∈ Metric.ball (0 : ℝ) δ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs_m.1]; linarith [hs_m.2, ht.2]
          rw [(hψ_d s hs_m).deriv, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hUV ⟨hball s hs_b, hKV hx⟩).2.le (abs_nonneg _))
        (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos ht.1] at hmv
      have hψ0 : ψ 0 = p.f (value p u x, value p v x, 0) := by simp [ψ]
      rw [hψ0] at hmv
      rw [abs_mul]
      calc _ ≤ ((M + ε) * |value p y x| * t) * |value p y x| :=
            mul_le_mul_of_nonneg_right hmv (abs_nonneg _)
        _ = (M + ε) * t * (value p y x) ^ 2 := by rw [← sq_abs (value p y x)]; ring
    have hcont_diff : ContinuousOn (fun x =>
        (p.f (value p u x + t * value p y x, value p v x, 0) - p.f (value p u x, value p v x, 0)) *
          value p y x) (domK p) :=
      (hcont_t.sub hcont_0).congr fun x _ => by
        change _ = p.f (value p (u + t • y) x, value p v x, 0) * value p y x - p.f (value p u x, value p v x, 0) * value p y x
        rw [value_add hL, value_smul]; ring
    have hsq_int : (∫ x in -(p.L / 2)..(p.L / 2), (value p y x) ^ 2) / p.L = L2NormSq p y := by
      have h := tsum_coef_mul_eq_integral hL y y
      rw [← L2Inner_self]; simpa only [L2Inner, sq] using h.symm
    rw [hφ_diff, abs_mul, abs_of_pos (inv_pos.mpr ht.1), abs_div, abs_of_pos hL]
    calc t⁻¹ * (|∫ x in -(p.L / 2)..(p.L / 2), _| / p.L)
        ≤ t⁻¹ * ((∫ x in -(p.L / 2)..(p.L / 2),
            |(p.f (value p u x + t * value p y x, value p v x, 0) - p.f (value p u x, value p v x, 0)) *
              value p y x|) / p.L) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs (by linarith)) hL.le)
            (inv_nonneg.mpr ht.1.le)
      _ ≤ t⁻¹ * ((∫ x in -(p.L / 2)..(p.L / 2), (M + ε) * t * (value p y x) ^ 2) / p.L) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right
              (intervalIntegral.integral_mono_on (by linarith)
                (hcont_diff.norm.intervalIntegrable_of_Icc (by linarith))
                ((continuous_const.mul ((continuous_value hL y).pow 2)).intervalIntegrable _ _)
                hpt_bd) hL.le)
            (inv_nonneg.mpr ht.1.le)
      _ = (M + ε) * ((∫ x in -(p.L / 2)..(p.L / 2), (value p y x) ^ 2) / p.L) := by
          rw [intervalIntegral.integral_const_mul]; field_simp [ht.1.ne', hL.ne']
      _ = (M + ε) * L2NormSq p y := by rw [hsq_int]
  have htend : Tendsto (fun t : ℝ => |t⁻¹ * (φ t - φ 0)|) (𝓝[>] 0)
      (𝓝 |L2Inner p (fderiv ℝ (fun u' => F p n 0 u' v) u y) y|) := by
    have h := hφ_d.tendsto_slope_zero_right
    simpa only [smul_eq_mul, zero_add] using h.abs
  have hle_eps : |L2Inner p (fderiv ℝ (fun u' => F p n 0 u' v) u y) y| ≤ (M + ε) * L2NormSq p y :=
    le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) hslope_bd)
  have hε_bd : ε * L2NormSq p y ≤ ε₀ := by
    have hpos : 0 < L2NormSq p y + 1 := by linarith [L2NormSq_nonneg p y]
    calc ε * L2NormSq p y = ε₀ * (L2NormSq p y / (L2NormSq p y + 1)) := by dsimp only [ε]; ring
      _ ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith)) hε₀.le
      _ = ε₀ := mul_one ε₀
  linarith

/-! ### 2. Critical eigenvector, simplicity, and spectral gap -/

section FoldSpectrum

variable {p : Model} (fc : FoldChartParams p) (n : ℕ) (r : Contact)

private lemma resting_bounds (hv : inside n (buildChart fc n) r.v) (_hh0 : (buildChart fc n).height r.v = 0) :
    let g := buildChart fc n
    |critical g r| < fc.fb.A₀ ∧ |critical g r| < fc.A_c ∧
    ‖r.v‖ < fc.fb.V₀ ∧ ‖r.v‖ < fc.fb.gp.V_g ∧ ‖r.v‖ ≤ fc.fb.C_u * fc.fb.V₀ ∧
    ‖resting g r‖ ≤ fc.fb.C_u * fc.fb.V₀ ∧ safe p 0 (resting g r) r.v := by
  let g := buildChart fc n
  have hvV : ‖r.v‖ < fc.V_c := hv.2.1
  have hvZ : ‖Q r.v‖ < fc.Z_c := hv.2.2
  have ha_le : |critical g r| ≤ fc.fb.A₀ / 4 := chart_fold_abs_le fc n hvZ
  have ha_c : |critical g r| < fc.A_c := by linarith [fc.hA_eq, fc.fb.hA₀_pos]
  have ha0 : |critical g r| < fc.fb.A₀ := by linarith [fc.fb.hA₀_pos]
  have hv0 : ‖r.v‖ < fc.fb.V₀ := by linarith [hvV, fc.hV_eq, fc.fb.hV₀_pos]
  have hv_g : ‖r.v‖ < fc.fb.gp.V_g := lt_of_lt_of_le hv0 fc.fb.hV₀_le
  have hv_Cu : ‖r.v‖ ≤ fc.fb.C_u * fc.fb.V₀ := by nlinarith [fc.fb.hC_u_ge, fc.fb.hV₀_pos]
  have hu_Cu : ‖resting g r‖ ≤ fc.fb.C_u * fc.fb.V₀ :=
    fc.fb.hnorm_graphU_le n (critical g r) r.v ha0 hv0
  have hs : safe p 0 (resting g r) r.v := fc.fb.hsafe_small _ _ hu_Cu hv_Cu
  exact ⟨ha0, ha_c, hv0, hv_g, hv_Cu, hu_Cu, hs⟩

theorem avg_phi_eq_one (hv : inside n (buildChart fc n) r.v) (hh0 : (buildChart fc n).height r.v = 0) :
    avg (phi (buildChart fc n) r) = 1 := by
  let g := buildChart fc n
  obtain ⟨ha0, _, hv0, hv_g, _, _, _⟩ := resting_bounds fc n r hv hh0
  have hU_d : DifferentiableAt ℝ (fun a => g.U a r.v) (critical g r) :=
    ((contDiffAt_graphU_five fc.fb.hL fc.fb.gp n (critical g r)
      (lt_of_lt_of_le hv_g fc.fb.gp.hV_le_R)).comp (critical g r)
      (contDiffAt_id.prodMk (contDiffAt_const (c := r.v)))).differentiableAt (by norm_num)
  have hcomp : HasDerivAt (fun a => avgCLM (g.U a r.v)) (avg (phi g r)) (critical g r) :=
    avgCLM.hasFDerivAt.comp_hasDerivAt (critical g r) hU_d.hasDerivAt
  have heq : (fun a => avgCLM (g.U a r.v)) =ᶠ[𝓝 (critical g r)] fun a => a := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (lt_of_lt_of_le ha0 fc.fb.hA₀_le))] with a ha
    exact (invariantAt_of_fluct_eq fc.fb.hL fc.fb.gp n g rfl ha hv_g).1
  exact hcomp.unique ((hasDerivAt_id (critical g r)).congr_of_eventuallyEq heq)

theorem proj_phi_eq (hv : inside n (buildChart fc n) r.v) (hh0 : (buildChart fc n).height r.v = 0) :
    proj n (phi (buildChart fc n) r) = phi (buildChart fc n) r := by
  let g := buildChart fc n
  obtain ⟨ha0, _, _, hv_g, _, _, _⟩ := resting_bounds fc n r hv hh0
  have hU_d : DifferentiableAt ℝ (fun a => g.U a r.v) (critical g r) :=
    ((contDiffAt_graphU_five fc.fb.hL fc.fb.gp n (critical g r)
      (lt_of_lt_of_le hv_g fc.fb.gp.hV_le_R)).comp (critical g r)
      (contDiffAt_id.prodMk (contDiffAt_const (c := r.v)))).differentiableAt (by norm_num)
  have hcomp : HasDerivAt (fun a => projCLM n (g.U a r.v)) (proj n (phi g r)) (critical g r) := by
    have h := comp_hd (projCLM n).hasFDerivAt hU_d.hasDerivAt
    rwa [projCLM_eq_proj] at h
  have heq : (fun a => projCLM n (g.U a r.v)) =ᶠ[𝓝 (critical g r)] fun a => g.U a r.v := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (lt_of_lt_of_le ha0 fc.fb.hA₀_le))] with a ha
    rw [projCLM_eq_proj]; exact (invariantAt_of_fluct_eq fc.fb.hL fc.fb.gp n g rfl ha hv_g).2.1
  exact hcomp.unique (hU_d.hasDerivAt.congr_of_eventuallyEq heq)

theorem deriv_speed_critical_eq_zero {B : Box} (hρ : max B.ρ (2 * Real.sqrt B.b) < fc.A_c) (hb : B.b < fc.V_c)
    (hv : inside n (buildChart fc n) r.v) (hh0 : (buildChart fc n).height r.v = 0) :
    deriv (fun a => speed p n (buildChart fc n) a r.v) (critical (buildChart fc n) r) = 0 := by
  let g := buildChart fc n
  obtain ⟨_, ha_c, _, _, _, _, _⟩ := resting_bounds fc n r hv hh0
  have hch := chartOK_buildChart fc n hρ hb
  have hmin := hch.2.2.2.2.2.1 (Q r.v) (by
    ext j; simp only [proj_apply, Q_apply]
    by_cases h : n = 0 ∨ j < n
    · simp [h]
    · have hj : r.v j = 0 := by rw [← hv.1, proj_apply, ite_eq_right h]
      have hj0 : j ≠ 0 := by rintro rfl; exact h (Or.inr (Nat.pos_of_ne_zero fun hn => h (Or.inl hn)))
      simp [h, hj, hj0]) (by simp [avg, Q_apply]) hv.2.2
  have havg_eq : avg r.v = g.hgt (critical g r) (Q r.v) := by
    change avg r.v - g.hgt (critical g r) (Q r.v) = 0 at hh0; linarith
  have hsp0 : speed p n g (critical g r) r.v = 0 :=
    ((hch.2.2.2.2.2.2 r.v hv (critical g r) ha_c).2.1).mpr havg_eq
  rw [speed_deriv_a_eq fc n ha_c hv hsp0]
  change _ * deriv (fun a' => g.hgt a' (Q r.v)) (g.fold (Q r.v)) = 0
  rw [hmin.2.1, mul_zero]

theorem eigen_zero_phi {B : Box} (hρ : max B.ρ (2 * Real.sqrt B.b) < fc.A_c) (hb : B.b < fc.V_c)
    (hv : inside n (buildChart fc n) r.v) (hh0 : (buildChart fc n).height r.v = 0) :
    eigen p n (buildChart fc n) r 0 (phi (buildChart fc n) r) := by
  let g := buildChart fc n
  obtain ⟨ha0, ha_c, hv0, hv_g, _, _, hs⟩ := resting_bounds fc n r hv hh0
  have hch := chartOK_buildChart fc n hρ hb
  have havg_eq : avg r.v = g.hgt (critical g r) (Q r.v) := by
    change avg r.v - g.hgt (critical g r) (Q r.v) = 0 at hh0; linarith
  have hsp0 : speed p n g (critical g r) r.v = 0 :=
    ((hch.2.2.2.2.2.2 r.v hv (critical g r) ha_c).2.1).mpr havg_eq
  have hsp_d0 := deriv_speed_critical_eq_zero fc n r hρ hb hv hh0
  refine ⟨proj_phi_eq fc n r hv hh0, fun j => ?_⟩
  have hU_cd : ContDiffAt ℝ 5 (fun a => g.U a r.v) (critical g r) :=
    (contDiffAt_graphU_five fc.fb.hL fc.fb.gp n (critical g r)
      (lt_of_lt_of_le hv_g fc.fb.gp.hV_le_R)).comp (critical g r)
      (contDiffAt_id.prodMk (contDiffAt_const (c := r.v)))
  have hF_d : DifferentiableAt ℝ (fun u => F p n 0 u r.v) (resting g r) :=
    ((contDiffAt_F fc.fb.hL n hs).comp (resting g r)
      ((contDiffAt_const (c := (0 : ℝ))).prodMk (contDiffAt_id.prodMk (contDiffAt_const (c := r.v))))).differentiableAt (by simp)
  have hFa_d : HasDerivAt (fun a => F p n 0 (g.U a r.v) r.v)
      (fderiv ℝ (fun u => F p n 0 u r.v) (resting g r) (phi g r)) (critical g r) :=
    comp_hd (g := fun u => F p n 0 u r.v) hF_d.hasFDerivAt (hU_cd.differentiableAt (by norm_num)).hasDerivAt
  have hsp_d_raw : HasDerivAt (fun a => speed p n g a r.v)
      (avgCLM (fderiv ℝ (fun u => F p n 0 u r.v) (resting g r) (phi g r))) (critical g r) :=
    comp_hd (g := avgCLM) avgCLM.hasFDerivAt hFa_d
  have hsp_d : HasDerivAt (fun a => speed p n g a r.v) 0 (critical g r) :=
    hsp_d_raw.congr_deriv (hsp_d_raw.deriv.symm.trans hsp_d0)
  have hdU_d : DifferentiableAt ℝ (deriv (fun a => g.U a r.v)) (critical g r) :=
    ((hU_cd.fderiv_right (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hprod_d : HasDerivAt (fun a => speed p n g a r.v • deriv (fun b => g.U b r.v) a) 0 (critical g r) := by
    have h := hsp_d.smul hdU_d.hasDerivAt
    rw [hsp0, zero_smul, zero_smul, add_zero] at h
    exact h
  let cj : X →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun u => u j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    (fun u => by change |u j| ≤ 1 * ‖u‖; rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) u j)
  have hL_d : HasDerivAt (fun a => cj (speed p n g a r.v • deriv (fun b => g.U b r.v) a - F p n 0 (g.U a r.v) r.v))
      (-fderiv ℝ (fun u => F p n 0 u r.v) (resting g r) (phi g r) j) (critical g r) := by
    have h := comp_hd cj.hasFDerivAt (hprod_d.sub hFa_d)
    rw [zero_sub, map_neg] at h
    exact h
  have hR_d : HasDerivAt (fun a => -μ p j * cj (g.U a r.v)) (-μ p j * phi g r j) (critical g r) :=
    (comp_hd cj.hasFDerivAt (hU_cd.differentiableAt (by norm_num)).hasDerivAt).const_mul (-μ p j)
  have heq : (fun a => cj (speed p n g a r.v • deriv (fun b => g.U b r.v) a - F p n 0 (g.U a r.v) r.v)) =ᶠ[𝓝 (critical g r)]
      fun a => -μ p j * cj (g.U a r.v) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (lt_of_lt_of_le ha0 fc.fb.hA₀_le))] with a ha
    have hinv := (invariantAt_of_fluct_eq fc.fb.hL fc.fb.gp n g rfl ha hv_g).2.2.2.2.2 j
    change avg (F p n 0 (g.U a r.v) r.v) * deriv (fun b => g.U b r.v) a j - F p n 0 (g.U a r.v) r.v j = -μ p j * g.U a r.v j
    change (avg (F p n 0 (g.U a r.v) r.v) • deriv (fun b => g.U b r.v) a - F p n 0 (g.U a r.v) r.v) j = -μ p j * g.U a r.v j at hinv
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hinv
    exact hinv
  have h := (hL_d.congr_of_eventuallyEq heq.symm).unique hR_d
  simpa [zero_smul, zero_sub] using h

private lemma norm_Q_le_of_eigen_zero (hv : inside n (buildChart fc n) r.v)
    (hh0 : (buildChart fc n).height r.v = 0) {y : X}
    (hey : eigen p n (buildChart fc n) r 0 y) :
    ‖Q y‖ ≤ (1 / 32 : ℝ) * (|avg y| + ‖Q y‖) := by
  let g := buildChart fc n
  obtain ⟨_, _, _, _, hv_Cu, hu_Cu, _⟩ := resting_bounds fc n r hv hh0
  set D := fderiv ℝ (fun u => F p n 0 u r.v) (resting g r)
  have hD_le : ‖D‖ ≤ μ p 1 / 32 := fc.fb.hD_u_F_small n (resting g r) r.v hu_Cu hv_Cu
  have hμ1 : 0 < μ p 1 := mu_pos fc.fb.hL one_pos
  have hQ_bd : ‖Q y‖ ≤ (μ p 1)⁻¹ * ‖D y‖ := by
    have hsq : (μ p 1 * ‖Q y‖) ^ 2 ≤ ‖D y‖ ^ 2 := by
      rw [mul_pow, norm_sq_eq_tsum, norm_sq_eq_tsum, ← tsum_mul_left]
      refine ((summable_sq (Q y)).mul_left _).tsum_le_tsum (fun j => ?_) (summable_sq (D y))
      by_cases hj : j = 0
      · subst hj; simp [Q_apply]; exact sq_nonneg _
      · have hlap := hey.2 j
        simp only [zero_smul, zero_sub] at hlap
        have hQ : Q y j = y j := by simp [Q_apply, hj]
        have hμj : μ p 1 ≤ μ p j := mu_mono p (Nat.one_le_iff_ne_zero.mpr hj)
        have hD_eq : D y j = μ p j * y j := by
          rw [lp.coeFn_neg, Pi.neg_apply] at hlap; linarith
        rw [hQ, hD_eq]
        have : (μ p 1) ^ 2 ≤ (μ p j) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (y j)]
    have h1 : μ p 1 * ‖Q y‖ ≤ ‖D y‖ := by
      nlinarith [norm_nonneg (Q y), norm_nonneg (D y)]
    rw [← div_eq_inv_mul, le_div_iff₀' hμ1]; exact h1
  have hy_norm : ‖y‖ ≤ |avg y| + ‖Q y‖ := by
    have hd : y = flat (avg y) + Q y := by simp [Q]
    calc ‖y‖ = ‖flat (avg y) + Q y‖ := congrArg norm hd
      _ ≤ ‖flat (avg y)‖ + ‖Q y‖ := norm_add_le _ _
      _ = |avg y| + ‖Q y‖ := by rw [norm_flat]
  calc ‖Q y‖ ≤ (μ p 1)⁻¹ * (‖D‖ * ‖y‖) := hQ_bd.trans (mul_le_mul_of_nonneg_left (D.le_opNorm y) (by positivity))
    _ ≤ (μ p 1)⁻¹ * ((μ p 1 / 32) * (|avg y| + ‖Q y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hD_le hy_norm (norm_nonneg y) (by positivity)) (by positivity)
    _ = (1 / 32 : ℝ) * (|avg y| + ‖Q y‖) := by field_simp [hμ1.ne']

theorem norm_Q_phi_le {B : Box} (hρ : max B.ρ (2 * Real.sqrt B.b) < fc.A_c) (hb : B.b < fc.V_c)
    (hv : inside n (buildChart fc n) r.v) (hh0 : (buildChart fc n).height r.v = 0) :
    ‖Q (phi (buildChart fc n) r)‖ ≤ 1 / 16 := by
  have h := norm_Q_le_of_eigen_zero fc n r hv hh0 (eigen_zero_phi fc n r hρ hb hv hh0)
  rw [avg_phi_eq_one fc n r hv hh0, abs_one] at h; linarith

theorem eigen_zero_simple {B : Box} (hρ : max B.ρ (2 * Real.sqrt B.b) < fc.A_c) (hb : B.b < fc.V_c)
    (hv : inside n (buildChart fc n) r.v) (hh0 : (buildChart fc n).height r.v = 0)
    (y : X) (hy : eigen p n (buildChart fc n) r 0 y) :
    y = avg y • phi (buildChart fc n) r := by
  let g := buildChart fc n
  let w := y - avg y • phi g r
  have hphi := eigen_zero_phi fc n r hρ hb hv hh0
  have hphi_avg := avg_phi_eq_one fc n r hv hh0
  have hw_avg : avg w = 0 := by
    change y 0 - avg y * phi g r 0 = 0
    change phi g r 0 = 1 at hphi_avg
    rw [hphi_avg, mul_one]; exact sub_self (avg y)
  have hw_proj : proj n w = w := by
    ext j; simp only [w, proj_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h : n = 0 ∨ j < n
    · simp [h]
    · have hy0 : y j = 0 := by rw [← hy.1, proj_apply, ite_eq_right h]
      have hp0 : phi g r j = 0 := by rw [← hphi.1, proj_apply, ite_eq_right h]
      simp [h, hy0, hp0]
  have hw_eig : eigen p n g r 0 w := ⟨hw_proj, fun j => by
    have h1 := hy.2 j; have h2 := hphi.2 j
    simp only [zero_smul, zero_sub] at h1 h2 ⊢
    change -(fderiv ℝ (fun u => F p n 0 u r.v) (resting g r) (y - avg y • phi g r) j) = -μ p j * (y j - avg y * phi g r j)
    rw [map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have h1' : -(fderiv ℝ (fun u => F p n 0 u r.v) (resting g r) y j) = -μ p j * y j := by
      simpa [lp.coeFn_neg] using h1
    have h2' : -(fderiv ℝ (fun u => F p n 0 u r.v) (resting g r) (phi g r) j) = -μ p j * phi g r j := by
      simpa [lp.coeFn_neg] using h2
    linear_combination h1' - avg y * h2'⟩
  have hbd := norm_Q_le_of_eigen_zero fc n r hv hh0 hw_eig
  rw [hw_avg, abs_zero, zero_add] at hbd
  have hQw0 : Q w = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg (Q w)])
  have hw0 : w = 0 := by
    have hd : w = flat (avg w) + Q w := by simp [Q]
    rw [hd, hw_avg, flat_zero, hQw0, add_zero]
  exact sub_eq_zero.mp hw0

theorem eigen_spectral_gap {B : Box} (hρ : max B.ρ (2 * Real.sqrt B.b) < fc.A_c) (hb : B.b < fc.V_c)
    (hv : inside n (buildChart fc n) r.v) (hh0 : (buildChart fc n).height r.v = 0)
    (l : ℝ) (y : X) (hy : eigen p n (buildChart fc n) r l y) (hy0 : y ≠ 0) (hl0 : l ≠ 0) :
    l ≤ -(μ p 1 / 2) := by
  let g := buildChart fc n
  obtain ⟨_, _, _, _, hv_Cu, hu_Cu, hs⟩ := resting_bounds fc n r hv hh0
  have hphi := eigen_zero_phi fc n r hρ hb hv hh0
  have hphi_avg := avg_phi_eq_one fc n r hv hh0
  have hphi_Q := norm_Q_phi_le fc n r hρ hb hv hh0
  set D := fderiv ℝ (fun u => F p n 0 u r.v) (resting g r)
  have hsym_D := fderiv_F_u_selfAdjoint fc.fb.hL n hs hphi.1 hy.1
  have hsym_lap := L2Inner_lap_symm hphi.2 hy.2
  have horth : L2Inner p (phi g r) y = 0 := by
    have hL : L2Inner p ((0 : ℝ) • phi g r - D (phi g r)) y = -L2Inner p (D (phi g r)) y := by
      rw [zero_smul, zero_sub, show -D (phi g r) = (-1 : ℝ) • D (phi g r) by simp, L2Inner_smul_left]; ring
    have hR : L2Inner p (phi g r) (l • y - D y) = l * L2Inner p (phi g r) y - L2Inner p (phi g r) (D y) := by
      rw [L2Inner_comm, L2Inner_sub_left, L2Inner_smul_left, L2Inner_comm p y _, L2Inner_comm p (D y) _]
    have hD_eq : L2Inner p (D (phi g r)) y = L2Inner p (phi g r) (D y) := hsym_D
    have h0 : l * L2Inner p (phi g r) y = 0 := by
      have hs' : L2Inner p ((0 : ℝ) • phi g r - D (phi g r)) y = L2Inner p (phi g r) (l • y - D y) := hsym_lap
      rw [hL, hR] at hs'
      linarith [hs', hD_eq]
    exact (mul_eq_zero.mp h0).resolve_left hl0
  have havg_le : (avg y) ^ 2 ≤ (1 / 256 : ℝ) * L2NormSq p (Q y) := by
    rw [L2Inner_split, hphi_avg, one_mul] at horth
    have hcs := L2Inner_cauchy_schwarz p (Q (phi g r)) (Q y)
    have h1 : |avg y| ≤ (1 / 16 : ℝ) * Real.sqrt (L2NormSq p (Q y)) := by
      calc |avg y| = |L2Inner p (Q (phi g r)) (Q y)| := by rw [show avg y = -L2Inner p (Q (phi g r)) (Q y) by linarith, abs_neg]
        _ ≤ Real.sqrt (L2NormSq p (Q (phi g r))) * Real.sqrt (L2NormSq p (Q y)) := hcs
        _ ≤ ‖Q (phi g r)‖ * Real.sqrt (L2NormSq p (Q y)) :=
            mul_le_mul_of_nonneg_right
              ((Real.sqrt_le_sqrt (L2NormSq_le_norm_sq p _)).trans_eq (Real.sqrt_sq (norm_nonneg _)))
              (Real.sqrt_nonneg _)
        _ ≤ (1 / 16 : ℝ) * Real.sqrt (L2NormSq p (Q y)) :=
            mul_le_mul_of_nonneg_right hphi_Q (Real.sqrt_nonneg _)
    have hsq := mul_self_le_mul_self (abs_nonneg (avg y)) h1
    rw [show |avg y| * |avg y| = (avg y) ^ 2 by rw [← sq, sq_abs],
      show ((1 / 16 : ℝ) * Real.sqrt (L2NormSq p (Q y))) * ((1 / 16 : ℝ) * Real.sqrt (L2NormSq p (Q y))) =
        (1 / 256 : ℝ) * (Real.sqrt (L2NormSq p (Q y))) ^ 2 by ring,
      Real.sq_sqrt (L2NormSq_nonneg p (Q y))] at hsq
    exact hsq
  have hQ_ge : (256 / 257 : ℝ) * L2NormSq p y ≤ L2NormSq p (Q y) := by
    have := L2NormSq_split p y; linarith
  have hDF_bd := L2Inner_fderiv_F_u_le fc.fb.hL hs hy.1 (by have := mu_pos fc.fb.hL one_pos; positivity)
    (fc.fb.hd1_f_small (resting g r) r.v hu_Cu hv_Cu)
  have hlap_bd := L2Inner_lap_self_le fc.fb.hL hy.2
  have hray : l * L2NormSq p y = L2Inner p (l • y - D y) y + L2Inner p (D y) y := by
    rw [L2Inner_sub_left, L2Inner_smul_left, L2Inner_self]; ring
  have hμ1 : 0 < μ p 1 := mu_pos fc.fb.hL one_pos
  have hl_mul : l * L2NormSq p y ≤ -(μ p 1 / 2) * L2NormSq p y := by
    have h1 := (abs_le.mp hDF_bd).2
    nlinarith [L2NormSq_nonneg p y, hQ_ge, hμ1]
  have hy_pos : 0 < L2NormSq p y := L2NormSq_pos_of_ne_zero hy0
  exact le_of_mul_le_mul_right hl_mul hy_pos

/-! ### 3. Intrinsic fold coefficients `Av`, `κ`, outgoing sign, and homogeneous roots -/

theorem Av_intrinsic (hv : inside n (buildChart fc n) r.v) (hh0 : (buildChart fc n).height r.v = 0) :
    Av p n (buildChart fc n) r (flat 1) ∈ Icc (-(3 / 2) : ℝ) (-(1 / 2)) := by
  obtain ⟨ha0, _, hv0, _, _, _, _⟩ := resting_bounds fc n r hv hh0
  exact fc.fb.hspeed_dv n (buildChart fc n) rfl (critical (buildChart fc n) r) r.v ha0 hv0

theorem kappa_intrinsic {B : Box} (hρ : max B.ρ (2 * Real.sqrt B.b) < fc.A_c) (hb : B.b < fc.V_c)
    (hv : inside n (buildChart fc n) r.v) (hh0 : (buildChart fc n).height r.v = 0) :
    κ p n (buildChart fc n) r ∈ Icc (5 / 24 : ℝ) (33 / 8) := by
  let g := buildChart fc n
  set a₀ := critical g r
  obtain ⟨ha0, ha_c, hv0, hv_g, _, _, _⟩ := resting_bounds fc n r hv hh0
  have hch := chartOK_buildChart fc n hρ hb
  have havg_eq : avg r.v = g.hgt a₀ (Q r.v) := by
    change avg r.v - g.hgt a₀ (Q r.v) = 0 at hh0; linarith
  have hdecomp : flat (avg r.v) + Q r.v = r.v := by simp [Q]
  have hpt : (a₀, flatCLM (g.hgt a₀ (Q r.v)) + Q r.v) = (a₀, r.v) := by
    rw [flatCLM_apply, ← havg_eq, hdecomp]
  have hsp_cd : ContDiffAt ℝ 2 (fun q : ℝ × X => speed p n g q.1 q.2) (a₀, r.v) :=
    (contDiffAt_speed_five_chart fc n ha0 hv0).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 5)
  have hlin_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (q.1, flatCLM q.2 + Q r.v)) (a₀, g.hgt a₀ (Q r.v)) :=
    contDiffAt_fst.prodMk (((flatCLM.contDiff.contDiffAt.of_le le_top).comp _ contDiffAt_snd).add contDiffAt_const)
  have hres_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => speed p n g q.1 (flat q.2 + Q r.v)) (a₀, g.hgt a₀ (Q r.v)) := by
    have hc := ContDiffAt.comp (g := fun q : ℝ × X => speed p n g q.1 q.2)
      (f := fun q : ℝ × ℝ => (q.1, flatCLM q.2 + Q r.v)) (a₀, g.hgt a₀ (Q r.v)) (hpt.symm ▸ hsp_cd) hlin_cd
    have heq : (fun q : ℝ × ℝ => speed p n g q.1 (flatCLM q.2 + Q r.v)) =
        fun q : ℝ × ℝ => speed p n g q.1 (flat q.2 + Q r.v) := funext fun q => by rw [flatCLM_apply]
    exact heq ▸ hc
  have hh_cd : ContDiffAt ℝ 2 (fun a' => g.hgt a' (Q r.v)) a₀ :=
    (ContDiffAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun a' : ℝ => (a', Q r.v))
      a₀ (chart_hgt_contDiffAt fc n ha0 hv.2.2) (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num)
  have hzero : ∀ᶠ a' in 𝓝 a₀, speed p n g a' (flat (g.hgt a' (Q r.v)) + Q r.v) = 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha_c)] with a' ha'
    have hmin := hch.2.2.2.2.2.1 (Q r.v) (by
      ext j; simp only [proj_apply, Q_apply]
      by_cases h : n = 0 ∨ j < n
      · simp [h]
      · have hj : r.v j = 0 := by rw [← hv.1, proj_apply, ite_eq_right h]
        have hj0 : j ≠ 0 := by rintro rfl; exact h (Or.inr (Nat.pos_of_ne_zero fun hn => h (Or.inl hn)))
        simp [h, hj, hj0]) (by simp [avg, Q_apply]) hv.2.2
    exact (hmin.2.2.2 a' ha').2.1
  have hdv_eq : deriv (fun b => speed p n g a₀ (flat b + Q r.v)) (g.hgt a₀ (Q r.v)) = Av p n g r (flat 1) := by
    rw [← havg_eq]
    have hline : HasDerivAt (fun b : ℝ => flat b + Q r.v) (flat 1) (avg r.v) := by
      have h1 := (flatCLM.hasFDerivAt.comp_hasDerivAt (avg r.v) (hasDerivAt_id (avg r.v))).add_const (Q r.v)
      have heq : (fun b : ℝ => flatCLM b + Q r.v) = fun b : ℝ => flat b + Q r.v :=
        funext fun b => by rw [flatCLM_apply]
      exact heq ▸ h1
    have hspd : DifferentiableAt ℝ (speed p n g a₀) r.v :=
      (hsp_cd.comp r.v (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
    have hspd' : HasFDerivAt (speed p n g a₀) (Av p n g r) (flat (avg r.v) + Q r.v) :=
      hdecomp.symm ▸ hspd.hasFDerivAt
    exact (hspd'.comp_hasDerivAt (avg r.v) hline).deriv
  have hAv := Av_intrinsic fc n r hv hh0
  have hrb_ne : deriv (fun b => speed p n g a₀ (flat b + Q r.v)) (g.hgt a₀ (Q r.v)) ≠ 0 := by
    rw [hdv_eq]; linarith [hAv.2]
  obtain ⟨hh1, hh2⟩ := implicit_1d_d1_d2 (r := fun a' b => speed p n g a' (flat b + Q r.v))
    (h := fun a' => g.hgt a' (Q r.v)) hres_cd hh_cd hzero hrb_ne
  have hd0 : deriv (fun a' => g.hgt a' (Q r.v)) a₀ = 0 := chart_fold_d0 fc n hv.2.2
  rw [hd0] at hh2
  have hD10 : iteratedDeriv 2 (fun t => speed p n g (a₀ + t * 1) (flat (g.hgt a₀ (Q r.v) + t * 0) + Q r.v)) 0 =
      iteratedDeriv 2 (fun a' => speed p n g a' r.v) a₀ := by
    let f : ℝ → ℝ := fun a' => speed p n g a' r.v
    have hfn : (fun t => speed p n g (a₀ + t * 1) (flat (g.hgt a₀ (Q r.v) + t * 0) + Q r.v)) =
        fun t => f (t + a₀) := funext fun t => by simp [f, ← havg_eq, hdecomp, add_comm]
    have h1 := congrFun (iteratedDeriv_comp_add_const 2 f a₀) 0
    rw [zero_add] at h1; rw [hfn, h1]
  dsimp only at hh2
  rw [hD10, hdv_eq] at hh2
  have h2κ : iteratedDeriv 2 (fun a' => speed p n g a' r.v) a₀ =
      -Av p n g r (flat 1) * iteratedDeriv 2 (fun a' => g.hgt a' (Q r.v)) a₀ := by
    rw [eq_div_iff (by linarith [hAv.2] : Av p n g r (flat 1) ≠ 0)] at hh2; linarith
  have hh_d2 := chart_hgt_d2 fc n ha_c hv.2.2
  change iteratedDeriv 2 (fun a' => speed p n g a' r.v) a₀ / 2 ∈ Icc (5 / 24 : ℝ) (33 / 8)
  rw [h2κ]
  constructor <;> nlinarith [hAv.1, hAv.2, hh_d2.1, hh_d2.2]

theorem speed_pos_Ioc {B : Box} (hρ : max B.ρ (2 * Real.sqrt B.b) < fc.A_c) (hb : B.b < fc.V_c)
    (hv : inside n (buildChart fc n) r.v) (hh0 : (buildChart fc n).height r.v = 0) :
    ∀ b ∈ Ioc (critical (buildChart fc n) r) B.ρ, 0 < speed p n (buildChart fc n) b r.v := by
  let g := buildChart fc n
  obtain ⟨_, ha_c, _, _, _, _, _⟩ := resting_bounds fc n r hv hh0
  have hch := chartOK_buildChart fc n hρ hb
  have havg_eq : avg r.v = g.hgt (critical g r) (Q r.v) := by
    change avg r.v - g.hgt (critical g r) (Q r.v) = 0 at hh0; linarith
  have hQp : proj n (Q r.v) = Q r.v := by
    ext j; simp only [proj_apply, Q_apply]
    by_cases h : n = 0 ∨ j < n
    · simp [h]
    · have hj : r.v j = 0 := by rw [← hv.1, proj_apply, ite_eq_right h]
      have hj0 : j ≠ 0 := by rintro rfl; exact h (Or.inr (Nat.pos_of_ne_zero fun hn => h (Or.inl hn)))
      simp [h, hj, hj0]
  have hmin := hch.2.2.2.2.2.1 (Q r.v) hQp (by simp [avg, Q_apply]) hv.2.2
  intro b hb_mem
  have hb_c : |b| < fc.A_c := abs_lt.mpr
    ⟨by linarith [(abs_lt.mp ha_c).1, hb_mem.1],
     by linarith [hb_mem.2, le_max_left B.ρ (2 * Real.sqrt B.b), hρ]⟩
  have hb0 : |b| < fc.fb.A₀ := by linarith [fc.hA_eq, fc.fb.hA₀_pos]
  have hs_lt : avg r.v < g.hgt b (Q r.v) := by
    rw [havg_eq]; exact (hmin.2.2.2 b hb_c).2.2.2.2 hb_mem.1.ne'
  have hs_hi : g.hgt b (Q r.v) < fc.V_c := by
    have hv_b : ‖flat (g.hgt b (Q r.v)) + Q r.v‖ < fc.V_c := (hmin.2.2.2 b hb_c).1.2.1
    have h1 : |g.hgt b (Q r.v)| ≤ ‖flat (g.hgt b (Q r.v)) + Q r.v‖ := by
      have := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (flat (g.hgt b (Q r.v)) + Q r.v) 0
      simpa [flat_apply, avg, Q_apply] using this
    exact lt_of_le_of_lt ((le_abs_self _).trans h1) hv_b
  have hnorm_s : ∀ s ∈ Icc (avg r.v) (g.hgt b (Q r.v)), ‖flat s + Q r.v‖ < fc.fb.V₀ := fun s hs_m => by
    have h1 : |avg r.v| ≤ ‖r.v‖ := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) r.v 0
    have hvV : ‖r.v‖ < fc.V_c := hv.2.1
    have h2 : |s| < fc.V_c := abs_lt.mpr ⟨by linarith [hvV, (abs_le.mp h1).1, hs_m.1],
      by linarith [hs_m.2, hs_hi]⟩
    have h3 : ‖flat s + Q r.v‖ ≤ |s| + ‖Q r.v‖ := (norm_add_le _ _).trans_eq (by rw [norm_flat])
    have hQv : ‖Q r.v‖ < fc.V_c / 4 := lt_of_lt_of_le hv.2.2 fc.hZ_le_V
    linarith [fc.hV_eq, fc.fb.hV₀_pos]
  let φ : ℝ → ℝ := fun s => speed p n g b (flat s + Q r.v)
  have hφ_d : ∀ s ∈ Icc (avg r.v) (g.hgt b (Q r.v)),
      HasDerivAt φ (fderiv ℝ (speed p n g b) (flat s + Q r.v) (flat 1)) s := fun s hs_m => by
    have hsp_d : DifferentiableAt ℝ (speed p n g b) (flat s + Q r.v) :=
      (ContDiffAt.comp (g := fun q : ℝ × X => speed p n g q.1 q.2) (f := fun v' : X => (b, v'))
        (flat s + Q r.v) (contDiffAt_speed_five_chart fc n hb0 (hnorm_s s hs_m))
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
    have hline : HasDerivAt (fun t : ℝ => flat t + Q r.v) (flat 1) s := by
      have h1 := (flatCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).add_const (Q r.v)
      have heq : (fun t : ℝ => flatCLM t + Q r.v) = fun t : ℝ => flat t + Q r.v :=
        funext fun t => by rw [flatCLM_apply]
      exact heq ▸ h1
    exact comp_hd hsp_d.hasFDerivAt hline
  have hmv := (convex_Icc (avg r.v) (g.hgt b (Q r.v))).image_sub_le_mul_sub_of_deriv_le
    (fun s hs_m => (hφ_d s hs_m).continuousAt.continuousWithinAt)
    (fun s hs_m => (hφ_d s (by rw [interior_Icc] at hs_m; exact Ioo_subset_Icc_self hs_m)).differentiableAt.differentiableWithinAt)
    (fun s hs_m => by
      rw [interior_Icc] at hs_m
      have hsm := Ioo_subset_Icc_self hs_m
      rw [(hφ_d s hsm).deriv]
      exact (fc.fb.hspeed_dv n g rfl b (flat s + Q r.v) hb0 (hnorm_s s hsm)).2)
    (avg r.v) (left_mem_Icc.mpr hs_lt.le) (g.hgt b (Q r.v)) (right_mem_Icc.mpr hs_lt.le) hs_lt.le
  have hφ0 : φ (g.hgt b (Q r.v)) = 0 := (hmin.2.2.2 b hb_c).2.1
  have hφa : φ (avg r.v) = speed p n g b r.v := by simp [φ, Q]
  rw [hφ0, hφa] at hmv; linarith

end FoldSpectrum

theorem roots_unique {p : Model} (fc : FoldChartParams p) {b : ℝ}
    (hb0 : 0 < b) (hb : b < min (fc.V_c / 4) ((fc.A_c / 2) ^ 2)) :
    roots p b = {center p b} ∧
    center p b ∈ Ioo (-(2 * Real.sqrt b)) (-(Real.sqrt b / 2)) ∧
    center p b = (buildChart fc 0).low (flat b) := by
  let g := buildChart fc 0
  have hbV : b < fc.V_c := by linarith [min_le_left (fc.V_c / 4) ((fc.A_c / 2) ^ 2)]
  have h2sb : 2 * Real.sqrt b < fc.A_c := by
    have h1 : b < (fc.A_c / 2) ^ 2 := lt_of_lt_of_le hb (min_le_right _ _)
    have h2 : Real.sqrt b < fc.A_c / 2 := by
      have := Real.sqrt_lt_sqrt hb0.le h1; rwa [Real.sqrt_sq (by linarith [fc.hA_pos])] at this
    linarith
  have h0Z : ‖(0 : X)‖ < fc.Z_c := by rw [norm_zero]; exact fc.hZ_pos
  have hf0 : g.fold 0 = 0 := (chartOK_buildChart fc 0 (B := ⟨b, 0, 0, 0⟩) (by simpa [fc.hA_pos] using h2sb) hbV).2.2.2.1
  have hh00 : g.hgt 0 0 = 0 := (chartOK_buildChart fc 0 (B := ⟨b, 0, 0, 0⟩) (by simpa [fc.hA_pos] using h2sb) hbV).2.2.2.2.1
  have hqL := (chart_hgt_quad fc 0 (a := -(2 * Real.sqrt b)) (z := 0) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) h0Z).1
  have hqR := (chart_hgt_quad fc 0 (a := -(Real.sqrt b / 2)) (z := 0) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith [Real.sqrt_nonneg b]) h0Z).2
  rw [hf0, hh00, sub_zero, sub_zero] at hqL hqR
  have hsqb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb0.le
  have hgtL : b < g.hgt (-(2 * Real.sqrt b)) 0 := by nlinarith
  have hgtR : g.hgt (-(Real.sqrt b / 2)) 0 < b := by nlinarith
  have hcont : ContinuousOn (fun a => g.hgt a 0) (Icc (-(2 * Real.sqrt b)) (-(Real.sqrt b / 2))) := fun a ha =>
    (ContinuousAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun t : ℝ => (t, (0 : X)))
      (chart_hgt_contDiffAt fc 0
        (abs_lt.mpr ⟨by linarith [ha.1, fc.hA_eq, fc.fb.hA₀_pos],
          by linarith [ha.2, Real.sqrt_nonneg b, fc.fb.hA₀_pos]⟩) h0Z).continuousAt
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨a₀, ha₀_m, ha₀_eq⟩ := intermediate_value_Icc'
    (by linarith [Real.sqrt_pos.mpr hb0] : -(2 * Real.sqrt b) ≤ -(Real.sqrt b / 2)) hcont ⟨hgtR.le, hgtL.le⟩
  have ha₀_oo : a₀ ∈ Ioo (-(2 * Real.sqrt b)) (-(Real.sqrt b / 2)) :=
    ⟨lt_of_le_of_ne ha₀_m.1 (by rintro rfl; linarith), lt_of_le_of_ne ha₀_m.2 (by rintro rfl; linarith)⟩
  have hQ_flat : Q (flat b) = 0 := by
    ext j; rw [Q_apply]; by_cases hj : j = 0 <;> simp [hj, flat_apply]
  have hsp_eq : ∀ a : ℝ, |a| < fc.A_c → (p.f (a, b, 0) = 0 ↔ b = g.hgt a 0) := fun a ha => by
    have hv_in : inside 0 g (flat b) := ⟨by ext j; simp [proj_apply],
      by rw [norm_flat, abs_of_pos hb0]; exact hbV, by rw [hQ_flat]; exact h0Z⟩
    have hch := chartOK_buildChart fc 0 (B := ⟨b, 0, 0, 0⟩) (by simpa [fc.hA_pos] using h2sb) hbV
    have hiff := (hch.2.2.2.2.2.2 (flat b) hv_in a ha).2.1
    have havg_b : avg (flat b) = b := by simp [avg, flat_apply]
    have hsp_f : speed p 0 g a (flat b) = p.f (a, b, 0) := by
      have hu_flat : g.U a (flat b) = flat a :=
        (hch.2.2.2.2.2.2 (flat b) hv_in a ha).1.2.2.1 hQ_flat
      have hs_safe : safe p 0 (flat a) (flat b) := by
        have hs := (hch.2.2.2.2.2.2 (flat b) hv_in a ha).1.2.2.2.1
        rwa [hu_flat] at hs
      have hmem : Memℓp (pointwise p p.f 0 (flat a) (flat b)) 2 := hs_safe.2.1
      have hq0 : q p 0 = 1 := by simp [q, mu_zero]
      rw [speed, hu_flat]
      change (proj 0 (bundle (pointwise p p.f 0 (flat a) (flat b)))) 0 = _
      have hp0 : (proj 0 (bundle (pointwise p p.f 0 (flat a) (flat b)))) 0 =
          (bundle (pointwise p p.f 0 (flat a) (flat b))) 0 := by simp [proj_apply]
      rw [hp0, show (bundle (pointwise p p.f 0 (flat a) (flat b))) 0 =
        pointwise p p.f 0 (flat a) (flat b) 0 by simp [bundle, dite_eq_left hmem]]
      change Real.sqrt (q p 0) * (∫ x in -(p.L / 2)..(p.L / 2), p.f (value p (flat a) x, value p (flat b) x, 0) * mode p 0 x) / p.L = _
      rw [hq0, Real.sqrt_one, one_mul]
      simp_rw [value_flat, mode_zero, mul_one]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      field_simp [fc.fb.hL.ne']; ring
    rwa [hsp_f, hQ_flat, havg_b] at hiff
  have hmono := chart_hgt_strictAntiOn fc 0 h0Z
  have hroots_eq : roots p b = {a₀} := by
    ext a; simp only [roots, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨ha_oo, haf⟩
      have ha_c : |a| < fc.A_c := abs_lt.mpr ⟨by linarith [ha_oo.1], by linarith [ha_oo.2, Real.sqrt_nonneg b, fc.hA_pos]⟩
      have ha_h : g.hgt a 0 = b := ((hsp_eq a ha_c).mp haf).symm
      exact hmono.injOn ⟨by linarith [ha_oo.1], by linarith [ha_oo.2, hf0, Real.sqrt_nonneg b]⟩
        ⟨by linarith [ha₀_oo.1], by linarith [ha₀_oo.2, hf0, Real.sqrt_nonneg b]⟩ (ha_h.trans ha₀_eq.symm)
    · rintro rfl
      refine ⟨ha₀_oo, (hsp_eq a (abs_lt.mpr ⟨by linarith [ha₀_oo.1], by linarith [ha₀_oo.2, Real.sqrt_nonneg b, fc.hA_pos]⟩)).mpr ha₀_eq.symm⟩
  have hcenter : center p b = a₀ := by rw [center, hroots_eq, csInf_singleton]
  have hlow : a₀ = g.low (flat b) := by
    have hv_in : inside 0 g (flat b) := ⟨by ext j; simp [proj_apply],
      by rw [norm_flat, abs_of_pos hb0]; exact hbV, by rw [hQ_flat]; exact h0Z⟩
    have ha_c : |a₀| < fc.A_c := abs_lt.mpr ⟨by linarith [ha₀_oo.1], by linarith [ha₀_oo.2, Real.sqrt_nonneg b, fc.hA_pos]⟩
    have hsp0 : speed p 0 g a₀ (flat b) = 0 := by
      have hch := chartOK_buildChart fc 0 (B := ⟨b, 0, 0, 0⟩) (by simpa [fc.hA_pos] using h2sb) hbV
      exact ((hch.2.2.2.2.2.2 (flat b) hv_in a₀ ha_c).2.1).mpr
        (by rw [hQ_flat, show avg (flat b) = b by simp [avg, flat_apply]]; exact ha₀_eq.symm)
    have hbr := branch_buildChart fc 0 (flat b) hv_in a₀ ha_c
      (by rw [hQ_flat, hf0]; linarith [ha₀_oo.2, Real.sqrt_nonneg b]) hsp0
    exact hbr.1.symm
  exact ⟨by rw [hcenter]; exact hroots_eq, by rwa [hcenter], by rw [hcenter]; exact hlow⟩

end FoldExit.Geometry
