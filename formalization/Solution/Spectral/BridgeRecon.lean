module

public import Solution.Spectral.BridgeCore

@[expose] public section

/-! # Spectral–Sobolev Reconstruction & Weak Derivative

Builds on `BridgeCore` to establish:
- `analysis_ibp`: integration by parts via Fubini
- `reconCLM`: bounded reconstruction `C(K, ℝ) × L²(K) →L[ℝ] X`
- `weakDerivCLM`: bounded weak derivative `X →L[ℝ] L²(K)`
- `value_has_weak_deriv`: FTC `value p u b - value p u a = ∫ x in a..b, weakDerivCLM p hL u x`
- `parseval_H1`: exact `H¹` Parseval identity
- `analysis_eq_reconCLM` and `value_analysis_eq` (via `cosine_parseval`)
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical RealInnerProductSpace
namespace FoldExit.Spectral

abbrev L2K (p : Model) := Lp ℝ 2 (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2)))

theorem norm_L2K_sq {p : Model} (hL : 0 < p.L) (g : L2K p) :
    ‖g‖ ^ 2 = ∫ x in -(p.L / 2)..(p.L / 2), ((g : ℝ → ℝ) x) ^ 2 := by
  rw [intervalIntegral.integral_of_le (by linarith), ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [sq])

lemma memLp_of_continuousOn_Ioc {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  exact MemLp.of_bound ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hC x (Ioc_subset_Icc_self hx))

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h : Continuous (fun x => f a x + ∑ i ∈ s, f i x) :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h

lemma continuous_sinPartial (p : Model) (u : X) (N : ℕ) :
    Continuous (fun x => ∑ j ∈ Finset.range N, (-((j : ℝ) * Real.pi / p.L) * coef p u j) * sinMode p j x) :=
  continuous_finset_sum_real _ fun j _ => continuous_const.mul (continuous_sinMode p j)

/-! ### Integration by parts via Fubini -/

theorem analysis_ibp {p : Model} (hL : 0 < p.L) {w g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))))
    (hftc : ∀ x ∈ domK p, w x - w (-(p.L / 2)) = ∫ t in -(p.L / 2)..x, g t)
    {j : ℕ} (hj : j ≠ 0) :
    ((j : ℝ) * Real.pi / p.L) * ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L) =
      -((∫ t in -(p.L / 2)..(p.L / 2), g t * sinMode p j t) / p.L) := by
  set a := -(p.L / 2); set b := p.L / 2
  have hab : a ≤ b := by simp only [a, b]; linarith
  have hc_ne : (j : ℝ) * Real.pi / p.L ≠ 0 := by positivity
  have hg_int : IntegrableOn g (Ioc a b) := hg.integrable one_le_two
  have hg_ii : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hg_int
  have h1 : ∫ x in a..b, w x * mode p j x = ∫ x in a..b, (∫ t in a..x, g t) * mode p j x := by
    have hsplit : ∀ x ∈ uIcc a b, w x * mode p j x =
        w a * mode p j x + (∫ t in a..x, g t) * mode p j x := fun x hx => by
      rw [uIcc_of_le hab] at hx
      have hsub : w x = w a + ∫ t in a..x, g t := by linarith [hftc x hx]
      rw [hsub, add_mul]
    have hw0 : ∫ x in a..b, w a * mode p j x = 0 := by
      rw [intervalIntegral.integral_const_mul]
      simp only [mode, ite_eq_right hj, intervalIntegral.integral_const_mul]
      rw [integral_cos_nat_mul_pi hL hj, mul_zero, mul_zero]
    rw [intervalIntegral.integral_congr hsplit]
    have hc_int : IntervalIntegrable (fun x => w a * mode p j x) volume a b :=
      Continuous.intervalIntegrable (continuous_const.mul (continuous_mode p j)) a b
    have hg_cont : ContinuousOn (fun x => ∫ t in a..x, g t) (Icc a b) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval
        (show IntegrableOn g (uIcc a b) volume by
          rw [uIcc_of_le hab]; exact hg_int.congr_set_ae Ioc_ae_eq_Icc.symm)
      simpa [uIcc_of_le hab] using hprim
    have hi_int : IntervalIntegrable (fun x => (∫ t in a..x, g t) * mode p j x) volume a b :=
      (hg_cont.mul (continuous_mode p j).continuousOn).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_add hc_int hi_int, hw0, zero_add]
  rw [h1]
  let S : Set (ℝ × ℝ) := {q | q.2 ≤ q.1}
  have hS_meas : MeasurableSet S := isClosed_le continuous_snd continuous_fst |>.measurableSet
  have hprod_int : Integrable (S.indicator fun q : ℝ × ℝ => g q.2 * mode p j q.1)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    have hdom : Integrable (fun q : ℝ × ℝ => Real.sqrt 2 * |g q.2|)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
      (integrableOn_const (hs := by simp [Real.volume_Ioc])).mul_prod hg_int.norm
    have hmeas : AEStronglyMeasurable (S.indicator fun q : ℝ × ℝ => g q.2 * mode p j q.1)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
      (((hg_int.aestronglyMeasurable.comp_snd).mul
        (((continuous_mode p j).continuousOn.aestronglyMeasurable measurableSet_Ioc).comp_fst))).indicator hS_meas
    refine hdom.mono' hmeas (ae_of_all _ fun q => ?_)
    by_cases hq : q ∈ S
    · rw [Set.indicator_of_mem hq, Real.norm_eq_abs, abs_mul]
      calc |g q.2| * |mode p j q.1| ≤ |g q.2| * Real.sqrt 2 :=
            mul_le_mul_of_nonneg_left (mode_abs_le p j q.1) (abs_nonneg _)
        _ = Real.sqrt 2 * |g q.2| := mul_comm _ _
    · rw [Set.indicator_of_notMem hq, norm_zero]; positivity
  have hlhs : ∫ x in a..b, (∫ t in a..x, g t) * mode p j x =
      ∫ x in Ioc a b, ∫ t in Ioc a b, S.indicator (fun q : ℝ × ℝ => g q.2 * mode p j q.1) (x, t) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [intervalIntegral.integral_of_le hx.1.le, ← integral_mul_const]
    have hae : (fun t => S.indicator (fun q : ℝ × ℝ => g q.2 * mode p j q.1) (x, t)) =ᵐ[volume.restrict (Ioc a b)]
        (Ioc a x).indicator (fun t => g t * mode p j x) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
        dsimp only
        by_cases htx : t ≤ x
        · rw [Set.indicator_of_mem (show (x, t) ∈ S from htx),
            Set.indicator_of_mem (⟨ht.1, htx⟩ : t ∈ Ioc a x)]
        · rw [Set.indicator_of_notMem (show (x, t) ∉ S from htx),
            Set.indicator_of_notMem (fun (h : t ∈ Ioc a x) => htx h.2)]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hx.2)]
  let K : ℝ → ℝ → ℝ := fun x t => S.indicator (fun q : ℝ × ℝ => g q.2 * mode p j q.1) (x, t)
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := hprod_int
  rw [hlhs, MeasureTheory.integral_integral_swap (f := K) hK_int]
  have hrhs : ∫ t in Ioc a b, ∫ x in Ioc a b, S.indicator (fun q : ℝ × ℝ => g q.2 * mode p j q.1) (x, t) =
      -(∫ t in a..b, g t * sinMode p j t) / ((j : ℝ) * Real.pi / p.L) := by
    have hinner : ∀ t ∈ Ioc a b,
        ∫ x in Ioc a b, S.indicator (fun q : ℝ × ℝ => g q.2 * mode p j q.1) (x, t) =
          -(g t * sinMode p j t) / ((j : ℝ) * Real.pi / p.L) := fun t ht => by
      have hind : ∫ x in Ioc a b, S.indicator (fun q : ℝ × ℝ => g q.2 * mode p j q.1) (x, t) =
          ∫ x in t..b, g t * mode p j x := by
        rw [intervalIntegral.integral_of_le ht.2]
        have hae : (fun x => S.indicator (fun q : ℝ × ℝ => g q.2 * mode p j q.1) (x, t))
            =ᵐ[volume.restrict (Ioc a b)] (Ioc t b).indicator (fun x => g t * mode p j x) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            compl_mem_ae_iff.mpr (measure_singleton t)] with x hx hne
          by_cases htx : t < x
          · rw [Set.indicator_of_mem (show (x, t) ∈ S from htx.le),
              Set.indicator_of_mem (⟨htx, hx.2⟩ : x ∈ Ioc t b)]
          · have hlt : x < t := lt_of_le_of_ne (le_of_not_gt htx) hne
            rw [Set.indicator_of_notMem (show (x, t) ∉ S from not_le.mpr hlt),
              Set.indicator_of_notMem (fun (h : x ∈ Ioc t b) => htx h.1)]
        rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_self_of_subset_left (Ioc_subset_Ioc_left ht.1.le)]
      rw [hind, intervalIntegral.integral_const_mul]
      have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => sinMode p j x / ((j : ℝ) * Real.pi / p.L))
        (fun x _ => ((hasDerivAt_sinMode p j x).div_const _).congr_deriv (by field_simp [hc_ne]))
        (Continuous.intervalIntegrable (continuous_mode p j) t b)
      rw [hft, sinMode_right_bdry hL j]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_div, intervalIntegral.integral_neg]
  rw [hrhs]; field_simp [hL.ne', hc_ne]

/-! ### Bounded reconstruction map `reconCLM : C(K, ℝ) × L²(K) →L[ℝ] X` -/

def reconWeight (p : Model) (j : ℕ) : ℝ :=
  if j = 0 then 0 else Real.sqrt (q p j / μ p j)

theorem reconWeight_nonneg (p : Model) (j : ℕ) : 0 ≤ reconWeight p j := by
  unfold reconWeight; split_ifs <;> positivity

theorem reconWeight_le {p : Model} (hL : 0 < p.L) (j : ℕ) :
    reconWeight p j ≤ Real.sqrt (1 + (p.L / Real.pi) ^ 2) := by
  unfold reconWeight; split_ifs with hj
  · positivity
  · refine Real.sqrt_le_sqrt ?_
    have hμ : 0 < μ p j := mu_pos hL (Nat.pos_of_ne_zero hj)
    have hμ1 : μ p 1 ≤ μ p j := mu_one_le (Nat.one_le_iff_ne_zero.mpr hj)
    have h1 : (μ p 1)⁻¹ = (p.L / Real.pi) ^ 2 := by unfold μ; simp [div_pow, inv_div]
    calc q p j / μ p j = 1 + (μ p j)⁻¹ := by unfold q; field_simp [hμ.ne']; ring
      _ ≤ 1 + (μ p 1)⁻¹ := add_le_add_right (inv_anti₀ (mu_pos hL zero_lt_one) hμ1) 1
      _ = 1 + (p.L / Real.pi) ^ 2 := by rw [h1]

def reconRaw (p : Model) (hL : 0 < p.L) (z : C(domK p, ℝ) × L2K p) (j : ℕ) : ℝ :=
  if j = 0 then
    (∫ x in -(p.L / 2)..(p.L / 2), z.1 (Set.projIcc (-(p.L / 2)) (p.L / 2) (by linarith) x)) / p.L
  else
    -reconWeight p j * ((∫ x in -(p.L / 2)..(p.L / 2), (z.2 : ℝ → ℝ) x * sinMode p j x) / p.L)

private lemma reconRaw_memℓp_and_bound {p : Model} (hL : 0 < p.L) (z : C(domK p, ℝ) × L2K p) :
    let M := Real.sqrt (1 + (p.L / Real.pi) ^ 2)
    Memℓp (reconRaw p hL z) 2 ∧
    ‖bundle (reconRaw p hL z)‖ ≤ Real.sqrt 2 * max 1 (M / Real.sqrt p.L) * ‖z‖ := by
  intro M
  have hg : MemLp (z.2 : ℝ → ℝ) 2 (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))) := Lp.memLp z.2
  obtain ⟨hsp, hsp_eq⟩ := sine_parseval hL hg
  have htail_sum : Summable fun j : ℕ => if j = 0 then (0 : ℝ) else (reconRaw p hL z j) ^ 2 := by
    refine (hsp.mul_left (M ^ 2)).of_nonneg_of_le (fun j => by split_ifs <;> positivity) fun j => ?_
    split_ifs with hj
    · exact mul_nonneg (sq_nonneg M) (sq_nonneg _)
    · simp only [reconRaw, ite_eq_right hj, mul_pow, neg_sq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (reconWeight_nonneg p j) (reconWeight_le hL j) 2) (sq_nonneg _)
  have hsum : Summable fun j : ℕ => (reconRaw p hL z j) ^ 2 :=
    (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr htail_sum).congr fun n => by simp)
  have hmem : Memℓp (reconRaw p hL z) 2 := (memℓp_two_iff_summable _).mpr hsum
  refine ⟨hmem, ?_⟩
  have h0 : |reconRaw p hL z 0| ≤ ‖z.1‖ := by
    have := domK_nonempty p hL
    unfold reconRaw; rw [ite_eq_left rfl, abs_div, abs_of_pos hL, div_le_iff₀ hL]
    calc |∫ x in -(p.L / 2)..(p.L / 2), z.1 (Set.projIcc (-(p.L / 2)) (p.L / 2) (by linarith) x)|
        ≤ ∫ _x in -(p.L / 2)..(p.L / 2), ‖z.1‖ :=
          intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (ae_of_all _ fun x _ => ContinuousMap.norm_coe_le_norm z.1 _)
            (Continuous.intervalIntegrable continuous_const _ _)
      _ = ‖z.1‖ * p.L := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have htail_le : ∑' j : ℕ, (if j = 0 then (0 : ℝ) else (reconRaw p hL z j) ^ 2) ≤
      (M / Real.sqrt p.L) ^ 2 * ‖z.2‖ ^ 2 := by
    calc _ ≤ ∑' j : ℕ, M ^ 2 * ((∫ x in -(p.L / 2)..(p.L / 2), (z.2 : ℝ → ℝ) x * sinMode p j x) / p.L) ^ 2 :=
          Summable.tsum_le_tsum (fun j => by
            split_ifs with hj
            · exact mul_nonneg (sq_nonneg M) (sq_nonneg _)
            · simp only [reconRaw, ite_eq_right hj, mul_pow, neg_sq]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (reconWeight_nonneg p j) (reconWeight_le hL j) 2) (sq_nonneg _))
            htail_sum (hsp.mul_left _)
      _ = M ^ 2 * ((∫ x in -(p.L / 2)..(p.L / 2), ((z.2 : ℝ → ℝ) x) ^ 2) / p.L) := by
          rw [tsum_mul_left, hsp_eq]
      _ = (M / Real.sqrt p.L) ^ 2 * ‖z.2‖ ^ 2 := by
          rw [← norm_L2K_sq hL z.2, div_pow, Real.sq_sqrt hL.le]; ring
  have hsq_bd : ‖bundle (reconRaw p hL z)‖ ^ 2 ≤
      (Real.sqrt 2 * max 1 (M / Real.sqrt p.L) * ‖z‖) ^ 2 := by
    rw [norm_sq_eq_tsum, tsum_congr (fun j => by rw [bundle_apply_of_mem hmem]),
      hsum.tsum_eq_zero_add]
    have hts : ∑' j : ℕ, (reconRaw p hL z (j + 1)) ^ 2 =
        ∑' j : ℕ, (if j = 0 then (0 : ℝ) else (reconRaw p hL z j) ^ 2) := by
      rw [htail_sum.tsum_eq_zero_add]; simp
    rw [hts]
    have h1 : (reconRaw p hL z 0) ^ 2 ≤ ‖z.1‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hm1 : 1 ≤ max 1 (M / Real.sqrt p.L) := le_max_left _ _
    have hm2 : M / Real.sqrt p.L ≤ max 1 (M / Real.sqrt p.L) := le_max_right _ _
    have hz1 : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
    have hz2 : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
    have hRHS : (Real.sqrt 2 * max 1 (M / Real.sqrt p.L) * ‖z‖) ^ 2 =
        2 * (max 1 (M / Real.sqrt p.L)) ^ 2 * ‖z‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hRHS]
    have hb1 : ‖z.1‖ ^ 2 ≤ (max 1 (M / Real.sqrt p.L)) ^ 2 * ‖z‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg z.1) (hz1.trans (le_mul_of_one_le_left (norm_nonneg z) hm1)) 2
      rwa [mul_pow] at this
    have hb2 : (M / Real.sqrt p.L) ^ 2 * ‖z.2‖ ^ 2 ≤ (max 1 (M / Real.sqrt p.L)) ^ 2 * ‖z‖ ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hm2 2) (pow_le_pow_left₀ (norm_nonneg _) hz2 2)
        (sq_nonneg _) (sq_nonneg _)
    linarith
  nlinarith [norm_nonneg (bundle (reconRaw p hL z)),
    show 0 ≤ Real.sqrt 2 * max 1 (M / Real.sqrt p.L) * ‖z‖ by positivity]

private lemma intervalIntegrable_L2K_mul_sinMode {p : Model} (hL : 0 < p.L) (g : L2K p) (j : ℕ) :
    IntervalIntegrable (fun x => (g : ℝ → ℝ) x * sinMode p j x) volume (-(p.L / 2)) (p.L / 2) := by
  have hg_ii : IntervalIntegrable (g : ℝ → ℝ) volume (-(p.L / 2)) (p.L / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (Lp.memLp g).integrable one_le_two
  exact hg_ii.mul_continuousOn (continuous_sinMode p j).continuousOn

@[no_expose] def reconCLM (p : Model) (hL : 0 < p.L) : C(domK p, ℝ) × L2K p →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun z => bundle (reconRaw p hL z)
      map_add' := fun z₁ z₂ => by
        ext j
        rw [lp.coeFn_add, Pi.add_apply,
          bundle_apply_of_mem (reconRaw_memℓp_and_bound hL (z₁ + z₂)).1,
          bundle_apply_of_mem (reconRaw_memℓp_and_bound hL z₁).1,
          bundle_apply_of_mem (reconRaw_memℓp_and_bound hL z₂).1]
        unfold reconRaw; split_ifs with hj
        · rw [← add_div]
          have hi1 : IntervalIntegrable (fun x => z₁.1 (Set.projIcc (-(p.L / 2)) (p.L / 2) (by linarith) x))
              volume (-(p.L / 2)) (p.L / 2) :=
            Continuous.intervalIntegrable (z₁.1.continuous.comp continuous_projIcc) _ _
          have hi2 : IntervalIntegrable (fun x => z₂.1 (Set.projIcc (-(p.L / 2)) (p.L / 2) (by linarith) x))
              volume (-(p.L / 2)) (p.L / 2) :=
            Continuous.intervalIntegrable (z₂.1.continuous.comp continuous_projIcc) _ _
          exact congrArg (· / p.L) (intervalIntegral.integral_add hi1 hi2)
        · have hae : (fun x => (((z₁ + z₂).2 : L2K p) : ℝ → ℝ) x * sinMode p j x)
              =ᵐ[volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))]
              fun x => (z₁.2 : ℝ → ℝ) x * sinMode p j x + (z₂.2 : ℝ → ℝ) x * sinMode p j x :=
            (Lp.coeFn_add z₁.2 z₂.2).mono fun x hx => by
              change (((z₁.2 + z₂.2 : L2K p) : ℝ → ℝ) x) * sinMode p j x = _
              rw [hx, Pi.add_apply, add_mul]
          rw [intervalIntegral.integral_of_le (by linarith), integral_congr_ae hae,
            ← intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_add (intervalIntegrable_L2K_mul_sinMode hL z₁.2 j)
              (intervalIntegrable_L2K_mul_sinMode hL z₂.2 j)]
          ring
      map_smul' := fun c z => by
        ext j
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          bundle_apply_of_mem (reconRaw_memℓp_and_bound hL (c • z)).1,
          bundle_apply_of_mem (reconRaw_memℓp_and_bound hL z).1]
        unfold reconRaw; split_ifs with hj
        · simp only [Prod.smul_fst, ContinuousMap.smul_apply, smul_eq_mul,
            intervalIntegral.integral_const_mul]; ring
        · have hae : (fun x => (((c • z).2 : L2K p) : ℝ → ℝ) x * sinMode p j x)
              =ᵐ[volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))]
              fun x => c * ((z.2 : ℝ → ℝ) x * sinMode p j x) :=
            (Lp.coeFn_smul c z.2).mono fun x hx => by
              change (((c • z.2 : L2K p) : ℝ → ℝ) x) * sinMode p j x = _
              rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [intervalIntegral.integral_of_le (by linarith), integral_congr_ae hae,
            ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
          ring }
    (Real.sqrt 2 * max 1 (Real.sqrt (1 + (p.L / Real.pi) ^ 2) / Real.sqrt p.L))
    (fun z => (reconRaw_memℓp_and_bound hL z).2)

/-! ### Weak derivative `weakDerivCLM : X →L[ℝ] L²(K)` -/

def sinPartial (p : Model) (u : X) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, (-((j : ℝ) * Real.pi / p.L) * coef p u j) * sinMode p j x

def sinPartialL2 (p : Model) (hL : 0 < p.L) (u : X) (N : ℕ) : L2K p :=
  let _ := hL
  (memLp_of_continuousOn_Ioc (continuous_sinPartial p u N).continuousOn).toLp (sinPartial p u N)

private lemma sinPartial_norm_sq {p : Model} (hL : 0 < p.L) (c : ℕ → ℝ) (s : Finset ℕ) :
    ∫ x in -(p.L / 2)..(p.L / 2), (∑ j ∈ s, c j * sinMode p j x) ^ 2 =
      p.L * ∑ j ∈ s, (if j = 0 then 0 else (c j) ^ 2) := by
  have hsq : ∀ x, (∑ j ∈ s, c j * sinMode p j x) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, c i * c j * (sinMode p i x * sinMode p j x) := fun x => by
    rw [sq, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hsq]
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hint_i : ∀ i ∈ s, Integrable (fun x => ∑ j ∈ s, c i * c j * (sinMode p i x * sinMode p j x))
      (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))) := fun i _ =>
    (Continuous.continuousOn (continuous_finset_sum_real _ fun j _ =>
      continuous_const.mul ((continuous_sinMode p i).mul (continuous_sinMode p j)))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [MeasureTheory.integral_finsetSum s hint_i]
  calc ∑ i ∈ s, ∫ x in Ioc (-(p.L / 2)) (p.L / 2), ∑ j ∈ s, c i * c j * (sinMode p i x * sinMode p j x)
      = ∑ i ∈ s, ∑ j ∈ s, c i * c j *
          (p.L * ((∫ x in -(p.L / 2)..(p.L / 2), sinMode p i x * sinMode p j x) / p.L)) :=
        Finset.sum_congr rfl fun i _ => by
          have hint_j : ∀ j ∈ s, Integrable (fun x => c i * c j * (sinMode p i x * sinMode p j x))
              (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))) := fun j _ =>
            (Continuous.continuousOn (continuous_const.mul
              ((continuous_sinMode p i).mul (continuous_sinMode p j)))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
          rw [MeasureTheory.integral_finsetSum s hint_j]
          exact Finset.sum_congr rfl fun j _ => by
            rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
            field_simp [hL.ne']
    _ = p.L * ∑ i ∈ s, (if i = 0 then 0 else (c i) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
        simp_rw [integral_sinMode_mul_sinMode hL i]
        by_cases hi0 : i = 0
        · simp [hi0]
        · have hterm : ∀ j, c i * c j * (p.L * (if i = 0 ∨ j = 0 then 0 else if i = j then 1 else 0)) =
              if j = i then c i ^ 2 * p.L else 0 := fun j => by
            by_cases hij : j = i
            · subst hij; simp [hi0, sq]
            · simp [hij, Ne.symm hij]
          rw [Finset.sum_congr rfl fun x _ => hterm x,
            Finset.sum_ite_eq' s i, ite_eq_left hi, ite_eq_right hi0]; ring

private lemma sinPartialL2_dist_sq {p : Model} (hL : 0 < p.L) (u : X) {m n : ℕ} (hmn : m ≤ n) :
    ‖sinPartialL2 p hL u n - sinPartialL2 p hL u m‖ ^ 2 =
      p.L * ∑ j ∈ Finset.Ico m n, (μ p j * (coef p u j) ^ 2) := by
  rw [norm_L2K_sq hL]
  have hae : (fun x => (((sinPartialL2 p hL u n - sinPartialL2 p hL u m : L2K p) : ℝ → ℝ) x) ^ 2)
      =ᵐ[volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))]
      fun x => (∑ j ∈ Finset.Ico m n, (-((j : ℝ) * Real.pi / p.L) * coef p u j) * sinMode p j x) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (sinPartialL2 p hL u n) (sinPartialL2 p hL u m),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Ioc (continuous_sinPartial p u n).continuousOn),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Ioc (continuous_sinPartial p u m).continuousOn)]
      with x hx hxn hxm
    simp only [hx, Pi.sub_apply]
    have hs : sinPartial p u n x - sinPartial p u m x =
        ∑ j ∈ Finset.Ico m n, (-((j : ℝ) * Real.pi / p.L) * coef p u j) * sinMode p j x := by
      unfold sinPartial
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) hmn, add_sub_cancel_left]
    exact congrArg (· ^ 2) (by rw [show (sinPartialL2 p hL u n : ℝ → ℝ) x = sinPartial p u n x from hxn,
      show (sinPartialL2 p hL u m : ℝ → ℝ) x = sinPartial p u m x from hxm]; exact hs)
  rw [intervalIntegral.integral_of_le (by linarith), integral_congr_ae hae,
    ← intervalIntegral.integral_of_le (by linarith), sinPartial_norm_sq hL]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = 0
  · subst hj; simp [mu_zero]
  · simp only [ite_eq_right hj, mul_pow, neg_sq, μ]

private lemma mu_coef_sq_le {p : Model} (u : X) (j : ℕ) :
    μ p j * (coef p u j) ^ 2 ≤ (u j) ^ 2 := by
  unfold coef; rw [div_pow, Real.sq_sqrt (q_pos p j).le]
  calc μ p j * ((u j) ^ 2 / q p j) = (μ p j / q p j) * (u j) ^ 2 := by ring
    _ ≤ 1 * (u j) ^ 2 := mul_le_mul_of_nonneg_right
        ((div_le_one (q_pos p j)).mpr (by unfold q; linarith)) (sq_nonneg _)
    _ = (u j) ^ 2 := one_mul _

theorem sinPartialL2_cauchy {p : Model} (hL : 0 < p.L) (u : X) :
    CauchySeq (sinPartialL2 p hL u) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hsum : Summable fun j : ℕ => μ p j * (coef p u j) ^ 2 :=
    (summable_sq u).of_nonneg_of_le (fun j => mul_nonneg (mu_nonneg p j) (sq_nonneg _))
      (mu_coef_sq_le u)
  have ht := hsum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht (ε ^ 2 / (2 * p.L)) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hle_bd : ∀ a b : ℕ, N ≤ a → a ≤ b →
      ‖sinPartialL2 p hL u b - sinPartialL2 p hL u a‖ < ε := fun a b ha hab => by
    have hsq := sinPartialL2_dist_sq hL u hab
    have hico : ∑ j ∈ Finset.Ico a b, μ p j * (coef p u j) ^ 2 =
        (∑ j ∈ Finset.range b, μ p j * (coef p u j) ^ 2) -
        (∑ j ∈ Finset.range a, μ p j * (coef p u j) ^ 2) := by
      have := Finset.sum_Ico_consecutive (fun j => μ p j * (coef p u j) ^ 2) (Nat.zero_le a) hab
      rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at this; linarith
    have ha_d := hN a ha; have hb_d := hN b (ha.trans hab)
    rw [Real.dist_eq, abs_lt] at ha_d hb_d
    have hlt : ‖sinPartialL2 p hL u b - sinPartialL2 p hL u a‖ ^ 2 < ε ^ 2 := by
      rw [hsq, hico]
      have : p.L * (ε ^ 2 / (2 * p.L) + ε ^ 2 / (2 * p.L)) = ε ^ 2 := by field_simp [hL.ne']; ring
      nlinarith
    nlinarith [norm_nonneg (sinPartialL2 p hL u b - sinPartialL2 p hL u a)]
  rcases le_total m n with h | h
  · rw [dist_eq_norm, norm_sub_rev]; exact hle_bd m n hm h
  · rw [dist_eq_norm]; exact hle_bd n m hn h

def weakDerivFun (p : Model) (hL : 0 < p.L) (u : X) : L2K p :=
  Classical.choose (cauchySeq_tendsto_of_complete (sinPartialL2_cauchy hL u))

theorem tendsto_sinPartialL2 (p : Model) (hL : 0 < p.L) (u : X) :
    Tendsto (sinPartialL2 p hL u) atTop (𝓝 (weakDerivFun p hL u)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (sinPartialL2_cauchy hL u))

theorem norm_weakDerivFun_sq (p : Model) (hL : 0 < p.L) (u : X) :
    ‖weakDerivFun p hL u‖ ^ 2 = p.L * ∑' j : ℕ, μ p j * (coef p u j) ^ 2 := by
  have hsum : Summable fun j : ℕ => μ p j * (coef p u j) ^ 2 :=
    (summable_sq u).of_nonneg_of_le (fun j => mul_nonneg (mu_nonneg p j) (sq_nonneg _))
      (mu_coef_sq_le u)
  have h1 : Tendsto (fun N => ‖sinPartialL2 p hL u N‖ ^ 2) atTop (𝓝 (‖weakDerivFun p hL u‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp (tendsto_sinPartialL2 p hL u)
  have h2 : Tendsto (fun N => ‖sinPartialL2 p hL u N‖ ^ 2) atTop
      (𝓝 (p.L * ∑' j : ℕ, μ p j * (coef p u j) ^ 2)) := by
    refine ((hsum.hasSum.tendsto_sum_nat).const_mul p.L).congr fun N => ?_
    have h0 : sinPartialL2 p hL u 0 = 0 := by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn_Ioc (continuous_sinPartial p u 0).continuousOn),
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2)))] with x hx hz
      rw [show (sinPartialL2 p hL u 0 : ℝ → ℝ) x = sinPartial p u 0 x from hx, hz]
      simp [sinPartial]
    have hsq := sinPartialL2_dist_sq hL u (Nat.zero_le N)
    rw [h0, sub_zero, Nat.Ico_zero_eq_range] at hsq
    exact hsq.symm
  exact tendsto_nhds_unique h1 h2

def weakDerivCLM (p : Model) (hL : 0 < p.L) : X →L[ℝ] L2K p :=
  LinearMap.mkContinuous
    { toFun := weakDerivFun p hL
      map_add' := fun u v => by
        have hsum_t : Tendsto (fun N => sinPartialL2 p hL u N + sinPartialL2 p hL v N) atTop
            (𝓝 (weakDerivFun p hL u + weakDerivFun p hL v)) :=
          (tendsto_sinPartialL2 p hL u).add (tendsto_sinPartialL2 p hL v)
        have heq : ∀ N, sinPartialL2 p hL (u + v) N = sinPartialL2 p hL u N + sinPartialL2 p hL v N :=
          fun N => by
            apply Lp.ext
            filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn_Ioc (continuous_sinPartial p (u + v) N).continuousOn),
              Lp.coeFn_add (sinPartialL2 p hL u N) (sinPartialL2 p hL v N),
              MemLp.coeFn_toLp (memLp_of_continuousOn_Ioc (continuous_sinPartial p u N).continuousOn),
              MemLp.coeFn_toLp (memLp_of_continuousOn_Ioc (continuous_sinPartial p v N).continuousOn)]
              with x h1 h2 h3 h4
            rw [show (sinPartialL2 p hL (u + v) N : ℝ → ℝ) x = sinPartial p (u + v) N x from h1,
              h2, Pi.add_apply,
              show (sinPartialL2 p hL u N : ℝ → ℝ) x = sinPartial p u N x from h3,
              show (sinPartialL2 p hL v N : ℝ → ℝ) x = sinPartial p v N x from h4]
            unfold sinPartial; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by simp [coef]; ring
        exact tendsto_nhds_unique ((tendsto_sinPartialL2 p hL (u + v)).congr heq) hsum_t
      map_smul' := fun c u => by
        have hsm_t : Tendsto (fun N => c • sinPartialL2 p hL u N) atTop (𝓝 (c • weakDerivFun p hL u)) :=
          (tendsto_sinPartialL2 p hL u).const_smul c
        have heq : ∀ N, sinPartialL2 p hL (c • u) N = c • sinPartialL2 p hL u N := fun N => by
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn_Ioc (continuous_sinPartial p (c • u) N).continuousOn),
            Lp.coeFn_smul c (sinPartialL2 p hL u N),
            MemLp.coeFn_toLp (memLp_of_continuousOn_Ioc (continuous_sinPartial p u N).continuousOn)]
            with x h1 h2 h3
          rw [show (sinPartialL2 p hL (c • u) N : ℝ → ℝ) x = sinPartial p (c • u) N x from h1,
            h2, Pi.smul_apply, smul_eq_mul,
            show (sinPartialL2 p hL u N : ℝ → ℝ) x = sinPartial p u N x from h3]
          unfold sinPartial; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp [coef]; ring
        exact tendsto_nhds_unique ((tendsto_sinPartialL2 p hL (c • u)).congr heq) hsm_t }
    (Real.sqrt p.L)
    (fun u => by
      change ‖weakDerivFun p hL u‖ ≤ Real.sqrt p.L * ‖u‖
      have hsq : ‖weakDerivFun p hL u‖ ^ 2 ≤ (Real.sqrt p.L * ‖u‖) ^ 2 := by
        rw [norm_weakDerivFun_sq p hL u, mul_pow, Real.sq_sqrt hL.le, norm_sq_eq_tsum]
        exact mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (mu_coef_sq_le u)
          ((summable_sq u).of_nonneg_of_le (fun j => mul_nonneg (mu_nonneg p j) (sq_nonneg _))
            (mu_coef_sq_le u)) (summable_sq u)) hL.le
      nlinarith [norm_nonneg (weakDerivFun p hL u),
        mul_nonneg (Real.sqrt_nonneg p.L) (norm_nonneg u)])

/-! ### Exact `H¹` Parseval, FTC, `analysis_eq_reconCLM`, and `value_analysis_eq` -/

theorem abs_integral_L2K_le {p : Model} (hL : 0 < p.L) {a b : ℝ}
    (ha : a ∈ domK p) (hb : b ∈ domK p) (g : L2K p) :
    |∫ x in a..b, (g : ℝ → ℝ) x| ≤ Real.sqrt p.L * ‖g‖ := by
  have h1_mem : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))) :=
    memLp_of_continuousOn_Ioc continuousOn_const
  have hsub : ∀ {c d : ℝ}, c ∈ domK p → d ∈ domK p → c ≤ d →
      |∫ x in c..d, (g : ℝ → ℝ) x| ≤ Real.sqrt p.L * ‖g‖ := fun {c d} hc hd hcd => by
    let ind : ℝ → ℝ := (Ioc c d).indicator (fun _ => (1 : ℝ))
    have hind_mem : MemLp ind 2 (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))) :=
      h1_mem.indicator measurableSet_Ioc.nullMeasurableSet
    let χ : L2K p := hind_mem.toLp ind
    have hinner : inner ℝ χ g = ∫ x in c..d, (g : ℝ → ℝ) x := by
      rw [L2.inner_def, intervalIntegral.integral_of_le hcd]
      have hae : (fun x => inner ℝ ((χ : ℝ → ℝ) x) ((g : ℝ → ℝ) x))
          =ᵐ[volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))]
          (Ioc c d).indicator (fun x => (g : ℝ → ℝ) x) :=
        (MemLp.coeFn_toLp hind_mem).mono fun x hx => by
          dsimp only
          rw [show (χ : ℝ → ℝ) x = ind x from hx, show inner ℝ (ind x) ((g : ℝ → ℝ) x) = (g : ℝ → ℝ) x * ind x from rfl]
          by_cases hxc : x ∈ Ioc c d
          · simp [ind, Set.indicator_of_mem hxc]
          · simp [ind, Set.indicator_of_notMem hxc]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioc hc.1 hd.2)]
    have hχ_norm : ‖χ‖ ≤ Real.sqrt p.L := by
      have hsq : ‖χ‖ ^ 2 ≤ p.L := by
        rw [norm_L2K_sq hL, intervalIntegral.integral_of_le (by linarith)]
        calc ∫ x in Ioc (-(p.L / 2)) (p.L / 2), ((χ : ℝ → ℝ) x) ^ 2
            ≤ ∫ _x in Ioc (-(p.L / 2)) (p.L / 2), (1 : ℝ) :=
              integral_mono_ae ((Lp.memLp χ).integrable_sq) (h1_mem.integrable_sq.congr (ae_of_all _ fun _ => by simp))
                ((MemLp.coeFn_toLp hind_mem).mono fun x hx => by
                  dsimp only
                  rw [show (χ : ℝ → ℝ) x = ind x from hx]
                  by_cases hxc : x ∈ Ioc c d <;> simp [ind, hxc])
          _ = p.L := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith)]; ring
      nlinarith [norm_nonneg χ, Real.sqrt_nonneg p.L, Real.sq_sqrt hL.le]
    calc |∫ x in c..d, (g : ℝ → ℝ) x| = |inner ℝ χ g| := by rw [hinner]
      _ ≤ ‖χ‖ * ‖g‖ := abs_real_inner_le_norm χ g
      _ ≤ Real.sqrt p.L * ‖g‖ := mul_le_mul_of_nonneg_right hχ_norm (norm_nonneg g)
  rcases le_total a b with h | h
  · exact hsub ha hb h
  · rw [intervalIntegral.integral_symm, abs_neg]; exact hsub hb ha h

theorem value_has_weak_deriv {p : Model} (hL : 0 < p.L) (u : X) {a b : ℝ}
    (ha : a ∈ domK p) (hb : b ∈ domK p) :
    value p u b - value p u a = ∫ x in a..b, ((weakDerivCLM p hL u : L2K p) : ℝ → ℝ) x := by
  have hfin : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, coef p u j * mode p j b) -
      (∑ j ∈ Finset.range N, coef p u j * mode p j a) =
      ∫ x in a..b, ((sinPartialL2 p hL u N : L2K p) : ℝ → ℝ) x := fun N => by
    have hd : ∀ x : ℝ, HasDerivAt (fun y => ∑ j ∈ Finset.range N, coef p u j * mode p j y)
        (sinPartial p u N x) x := fun x => by
      unfold sinPartial
      exact HasDerivAt.fun_sum (u := Finset.range N) fun j _ =>
        ((hasDerivAt_mode p j x).const_mul (coef p u j)).congr_deriv (by ring)
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((continuous_sinPartial p u N).intervalIntegrable a b)
    rw [← hft]
    have hsub : uIoc a b ⊆ Ioc (-(p.L / 2)) (p.L / 2) := fun x hx => by
      rw [mem_uIoc] at hx; rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_le_of_lt ha.1 h1, h2.trans hb.2⟩
      · exact ⟨lt_of_le_of_lt hb.1 h1, h2.trans ha.2⟩
    have hae := (ae_restrict_iff' measurableSet_Ioc).mp
      (MemLp.coeFn_toLp (memLp_of_continuousOn_Ioc (a := -(p.L / 2)) (b := p.L / 2)
        (continuous_sinPartial p u N).continuousOn))
    exact intervalIntegral.integral_congr_ae (hae.mono fun x hx hmem => (hx (hsub hmem)).symm)
  have hsum_v : ∀ x : ℝ, Tendsto (fun N => ∑ j ∈ Finset.range N, coef p u j * mode p j x)
      atTop (𝓝 (value p u x)) := fun x =>
    (Summable.of_norm (((summable_abs_coef hL u).mul_left (Real.sqrt 2)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun j => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |coef p u j| * |mode p j x|
            ≤ |coef p u j| * Real.sqrt 2 := mul_le_mul_of_nonneg_left (mode_abs_le p j x) (abs_nonneg _)
          _ = Real.sqrt 2 * |coef p u j| := mul_comm _ _)).hasSum.tendsto_sum_nat
  have hlhs : Tendsto (fun N => (∑ j ∈ Finset.range N, coef p u j * mode p j b) -
      (∑ j ∈ Finset.range N, coef p u j * mode p j a)) atTop (𝓝 (value p u b - value p u a)) :=
    (hsum_v b).sub (hsum_v a)
  have hrhs : Tendsto (fun N => ∫ x in a..b, ((sinPartialL2 p hL u N : L2K p) : ℝ → ℝ) x)
      atTop (𝓝 (∫ x in a..b, ((weakDerivCLM p hL u : L2K p) : ℝ → ℝ) x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_sinPartialL2 p hL u)
      (ε / (Real.sqrt p.L + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hsub_uIoc : uIoc a b ⊆ Ioc (-(p.L / 2)) (p.L / 2) := fun x hx => by
      rw [mem_uIoc] at hx; rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_le_of_lt ha.1 h1, h2.trans hb.2⟩
      · exact ⟨lt_of_le_of_lt hb.1 h1, h2.trans ha.2⟩
    have hii : ∀ g : L2K p, IntervalIntegrable (g : ℝ → ℝ) volume a b := fun g => by
      have hg_int : IntegrableOn (g : ℝ → ℝ) (Ioc (-(p.L / 2)) (p.L / 2)) volume :=
        (Lp.memLp g).integrable one_le_two
      rw [intervalIntegrable_iff]
      exact hg_int.mono_set hsub_uIoc
    rw [← intervalIntegral.integral_sub (hii _) (hii _)]
    have hae : (fun x => ((sinPartialL2 p hL u n : L2K p) : ℝ → ℝ) x -
        ((weakDerivCLM p hL u : L2K p) : ℝ → ℝ) x) =ᵐ[volume.restrict (uIoc a b)]
        ((sinPartialL2 p hL u n - weakDerivCLM p hL u : L2K p) : ℝ → ℝ) :=
      ((Lp.coeFn_sub (sinPartialL2 p hL u n) (weakDerivCLM p hL u)).filter_mono
        (MeasureTheory.ae_mono (Measure.restrict_mono hsub_uIoc le_rfl))).mono fun x hx => hx.symm
    rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae)]
    have hd := abs_integral_L2K_le hL ha hb (sinPartialL2 p hL u n - weakDerivCLM p hL u)
    have hn_bd : ‖sinPartialL2 p hL u n - weakDerivCLM p hL u‖ < ε / (Real.sqrt p.L + 1) := by
      change ‖sinPartialL2 p hL u n - weakDerivFun p hL u‖ < ε / (Real.sqrt p.L + 1)
      simpa [dist_eq_norm] using hN n hn
    have hmul : Real.sqrt p.L * (ε / (Real.sqrt p.L + 1)) < ε := by
      have : (Real.sqrt p.L + 1) * (ε / (Real.sqrt p.L + 1)) = ε := by field_simp
      nlinarith [Real.sqrt_nonneg p.L, hε]
    exact hd.trans_lt (by nlinarith [Real.sqrt_nonneg p.L])
  exact tendsto_nhds_unique hlhs (hrhs.congr fun N => (hfin N).symm)

theorem parseval_H1 {p : Model} (hL : 0 < p.L) (u : X) :
    ‖u‖ ^ 2 =
      (∫ x in -(p.L / 2)..(p.L / 2), (value p u x) ^ 2) / p.L +
      (∫ x in -(p.L / 2)..(p.L / 2), ((weakDerivCLM p hL u : L2K p) : ℝ → ℝ) x ^ 2) / p.L := by
  have hv_l2 : MemLp (value p u) 2 (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))) :=
    memLp_of_continuousOn_Ioc (continuous_value hL u).continuousOn
  have hcos := (cosine_parseval hL hv_l2).2
  have hcos_eq : ∑' j : ℕ, ((∫ x in -(p.L / 2)..(p.L / 2), value p u x * mode p j x) / p.L) ^ 2 =
      ∑' j : ℕ, (coef p u j) ^ 2 := by
    refine tsum_congr fun j => ?_
    have h := analysis_value_eq hL u j
    unfold analysis at h; unfold coef
    congr 1
    have hq_ne : Real.sqrt (q p j) ≠ 0 := (Real.sqrt_pos_of_pos (q_pos p j)).ne'
    have heq : (∫ x in -(p.L / 2)..(p.L / 2), value p u x * mode p j x) / p.L =
        (Real.sqrt (q p j) * (∫ x in -(p.L / 2)..(p.L / 2), value p u x * mode p j x) / p.L) /
        Real.sqrt (q p j) := by field_simp [hL.ne', hq_ne]
    rw [heq, h]
  have hsin := norm_weakDerivFun_sq p hL u
  have hsin_eq : (∫ x in -(p.L / 2)..(p.L / 2), ((weakDerivCLM p hL u : L2K p) : ℝ → ℝ) x ^ 2) / p.L =
      ∑' j : ℕ, μ p j * (coef p u j) ^ 2 := by
    rw [← norm_L2K_sq hL]; change ‖weakDerivFun p hL u‖ ^ 2 / p.L = _
    rw [hsin, mul_div_cancel_left₀ _ hL.ne']
  rw [← hcos, hcos_eq, hsin_eq]
  have hs1 : Summable fun j : ℕ => (coef p u j) ^ 2 :=
    (summable_sq u).of_nonneg_of_le (fun _ => sq_nonneg _) fun j => by
      unfold coef; rw [div_pow, Real.sq_sqrt (q_pos p j).le]
      exact div_le_self (sq_nonneg _) (q_ge_one p j)
  have hs2 : Summable fun j : ℕ => μ p j * (coef p u j) ^ 2 :=
    (summable_sq u).of_nonneg_of_le (fun j => mul_nonneg (mu_nonneg p j) (sq_nonneg _))
      (mu_coef_sq_le u)
  rw [← hs1.tsum_add hs2, norm_sq_eq_tsum]
  refine tsum_congr fun j => ?_
  unfold coef; rw [div_pow, Real.sq_sqrt (q_pos p j).le]
  have hqp : q p j ≠ 0 := (q_pos p j).ne'
  rw [show q p j = 1 + μ p j from rfl] at hqp ⊢
  field_simp [hqp]

theorem analysis_eq_reconCLM {p : Model} (hL : 0 < p.L) {w : C(domK p, ℝ)} {g : L2K p}
    (hftc : ∀ x ∈ domK p,
      w (Set.projIcc (-(p.L / 2)) (p.L / 2) (by linarith) x) -
      w ⟨-(p.L / 2), le_rfl, by linarith⟩ =
        ∫ t in -(p.L / 2)..x, (g : ℝ → ℝ) t) :
    let wExt : ℝ → ℝ := fun x => w (Set.projIcc (-(p.L / 2)) (p.L / 2) (by linarith) x)
    Memℓp (analysis p wExt) 2 ∧ bundle (analysis p wExt) = reconCLM p hL (w, g) := by
  intro wExt
  have heq : analysis p wExt = reconRaw p hL (w, g) := by
    funext j; by_cases hj : j = 0
    · subst hj; simp [analysis, reconRaw, q_zero, mode, wExt]
    · have hibp := analysis_ibp hL (Lp.memLp g) (w := wExt) (fun x hx => by
        have h0 : Set.projIcc (-(p.L / 2)) (p.L / 2) (by linarith) (-(p.L / 2)) =
            ⟨-(p.L / 2), le_rfl, by linarith⟩ := Set.projIcc_of_mem _ ⟨le_rfl, by linarith⟩
        simpa [wExt, h0] using hftc x hx) hj
      have hμ_sq : Real.sqrt (μ p j) = (j : ℝ) * Real.pi / p.L := by
        unfold μ; exact Real.sqrt_sq (by positivity)
      have hμ_ne : Real.sqrt (μ p j) ≠ 0 := by rw [hμ_sq]; positivity
      unfold analysis reconRaw reconWeight
      rw [ite_eq_right hj, ite_eq_right hj, Real.sqrt_div (q_pos p j).le]
      rw [← hμ_sq] at hibp
      have : (∫ x in -(p.L / 2)..(p.L / 2), wExt x * mode p j x) / p.L =
          -((∫ t in -(p.L / 2)..(p.L / 2), (g : ℝ → ℝ) t * sinMode p j t) / p.L) / Real.sqrt (μ p j) :=
        eq_div_of_mul_eq hμ_ne (by linarith [hibp])
      rw [show Real.sqrt (q p j) * (∫ x in -(p.L / 2)..(p.L / 2), wExt x * mode p j x) / p.L =
          Real.sqrt (q p j) * ((∫ x in -(p.L / 2)..(p.L / 2), wExt x * mode p j x) / p.L) by ring,
        this]; ring
  rw [heq]
  exact ⟨(reconRaw_memℓp_and_bound hL (w, g)).1, rfl⟩

/-- 12-line `cosine_parseval` proof of `value_analysis_eq`. -/
theorem value_analysis_eq {p : Model} (hL : 0 < p.L) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (domK p))
    (hmem : Memℓp (analysis p w) 2) :
    ∀ x ∈ domK p, value p (bundle (analysis p w)) x = w x := by
  let u : X := bundle (analysis p w)
  let δ : ℝ → ℝ := fun x => value p u x - w x
  have hδ_cont : ContinuousOn δ (domK p) := (continuous_value hL u).continuousOn.sub hw_cont
  have hδ_l2 : MemLp δ 2 (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))) :=
    memLp_of_continuousOn_Ioc hδ_cont
  have hzero_coeff : ∀ j : ℕ, (∫ x in -(p.L / 2)..(p.L / 2), δ x * mode p j x) / p.L = 0 := fun j => by
    have h3 : analysis p (value p u) j = analysis p w j :=
      (analysis_value_eq hL u j).trans (bundle_apply_of_mem hmem j)
    unfold analysis at h3
    have hq_ne : Real.sqrt (q p j) ≠ 0 := (Real.sqrt_pos_of_pos (q_pos p j)).ne'
    have hint_eq : ∫ x in -(p.L / 2)..(p.L / 2), value p u x * mode p j x =
        ∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x := by
      have hmul := congrArg (fun t => t * p.L / Real.sqrt (q p j)) h3
      field_simp [hL.ne', hq_ne] at hmul
      exact hmul
    have hiv : IntervalIntegrable (fun x => value p u x * mode p j x) volume (-(p.L / 2)) (p.L / 2) :=
      Continuous.intervalIntegrable ((continuous_value hL u).mul (continuous_mode p j)) _ _
    have hiw : IntervalIntegrable (fun x => w x * mode p j x) volume (-(p.L / 2)) (p.L / 2) :=
      (hw_cont.mul (continuous_mode p j).continuousOn).intervalIntegrable_of_Icc (by linarith)
    simp only [δ, sub_mul, intervalIntegral.integral_sub hiv hiw, hint_eq, sub_self, zero_div]
  have hint_sq0 : ∫ x in -(p.L / 2)..(p.L / 2), (δ x) ^ 2 = 0 := by
    have hcp := (cosine_parseval hL hδ_l2).2
    simp_rw [hzero_coeff, zero_pow (by norm_num : 2 ≠ 0), tsum_zero] at hcp
    exact (div_eq_zero_iff.mp hcp.symm).resolve_right hL.ne'
  intro x hx
  by_contra hne
  have hpos : 0 < (δ x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hsq_cont : ContinuousOn (fun y => (δ y) ^ 2) (domK p) := hδ_cont.pow 2
  obtain ⟨r, hr, hr_bd⟩ := Metric.continuousWithinAt_iff.mp (hsq_cont x hx) ((δ x) ^ 2 / 2) (half_pos hpos)
  set c := max (-(p.L / 2)) (x - r / 2)
  set d := min (p.L / 2) (x + r / 2)
  have hcd : c < d := by
    simp only [c, d, lt_min_iff, max_lt_iff]
    exact ⟨⟨by linarith, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hsub : Icc c d ⊆ domK p := fun y hy => ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩
  have hlo : ∀ y ∈ Icc c d, (δ x) ^ 2 / 2 ≤ (δ y) ^ 2 := fun y hy => by
    have hd : dist y x < r := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1, le_max_right (-(p.L / 2)) (x - r / 2)],
        by linarith [hy.2, min_le_right (p.L / 2) (x + r / 2)]⟩
    have := hr_bd (hsub hy) hd; rw [Real.dist_eq, abs_lt] at this; linarith
  have hpos_int : 0 < ∫ y in -(p.L / 2)..(p.L / 2), (δ y) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have h2 : (δ x) ^ 2 / 2 * (d - c) ≤ ∫ y in Ioc c d, (δ y) ^ 2 := by
      calc (δ x) ^ 2 / 2 * (d - c) = ∫ _y in c..d, (δ x) ^ 2 / 2 := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ y in c..d, (δ y) ^ 2 :=
            intervalIntegral.integral_mono_on hcd.le (Continuous.intervalIntegrable continuous_const _ _)
              ((hsq_cont.mono hsub).intervalIntegrable_of_Icc hcd.le) hlo
        _ = ∫ y in Ioc c d, (δ y) ^ 2 := intervalIntegral.integral_of_le hcd.le
    have h3 : ∫ y in Ioc c d, (δ y) ^ 2 ≤ ∫ y in Ioc (-(p.L / 2)) (p.L / 2), (δ y) ^ 2 :=
      setIntegral_mono_set hδ_l2.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc (le_max_left _ _) (min_le_left _ _)))
    have : 0 < (δ x) ^ 2 / 2 * (d - c) := by positivity
    linarith
  linarith

end FoldExit.Spectral
