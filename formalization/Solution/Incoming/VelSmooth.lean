module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.BridgeCore
public import Solution.Spectral.Bridge
public import Solution.PDE.Mild
public import Solution.PDE.StrongMild
public import Solution.Incoming.CoupledPDE
public import Solution.Incoming.CoupledFlow

public section

/-! # Rank-Uniform Parabolic `X²` (`H²`) Smoothing and Slow Velocity Bound

Reminder on `Scale.lean` indexing:
- `X = lp 2` stores `u j = √(q p j) * analysis_j`, so `‖u‖` is `H¹`.
- `normS p 2 u = √(∑' j, q p j * (u j)^2) = √(∑' j, q p j ^ 2 * analysis_j^2)` is `H²`.

Proves rank-uniformly (`n : ℕ`, including PDE `n = 0`):
- `mild_normS2_bound`: `H²` smoothing of mild solutions on `(s, T]`
- `G_normS2_bound`: `normS p 2 (G^ε(u, v)) ≤ C_G2 * (1 + (normS p 2 u)^2 + (normS p 2 v)^2)`
  via finite-mode truncation + 2 IBPs + Bessel (zero boundary terms since `u_N'(±L/2) = v_N'(±L/2) = 0`)
- `norm_V_slow_of_coupled`: `‖V_slow‖ ≤ C_V * (1 + (e * t)⁻¹)` for any `proj n V_slow = V_slow` and
  `lap p (v t) (V_slow - G^ε(u t, v t))` with `2 ≤ t` and `e * t ≤ 2 * ip.rp.b_max`.
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff NNReal

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

/-! ### 1. Finite-mode `X²` (`H²`) norm and parabolic smoothing -/

private lemma integrableOn_sub_rpow_neg' {s t α : ℝ} (hst : s < t) (hα : 0 < α) :
    IntegrableOn (fun r : ℝ => (t - r) ^ (α - 1)) (Ioc s t) := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (α - 1)) volume 0 (t - s) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 := h1.comp_sub_left t
  rw [show t - 0 = t by ring, show t - (t - s) = s by ring] at h2
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp h2.symm

private lemma integral_Ioo_eq_Ioc' {f : ℝ → ℝ} {a b : ℝ} :
    ∫ x in Ioo a b, f x = ∫ x in Ioc a b, f x :=
  MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b :=
      (IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)).congr_ae
        (ae_of_all _ fun x => Finset.sum_apply x s f)
    rw [intervalIntegral.integral_add h1 h2, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun r => L (f r)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private def normS2FinCLM (p : Model) (N : ℕ) : X →L[ℝ] PiLp 2 (fun _ : Fin N => ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 (fun j : Fin N => Real.sqrt (q p j.val) * u j.val)
      map_add' := fun _ _ => by ext j; simp [mul_add]
      map_smul' := fun _ _ => by ext j; simp [smul_eq_mul]; ring }
    (Real.sqrt (q p N))
    fun u => by
      have hsq : ‖WithLp.toLp 2 (fun j : Fin N => Real.sqrt (q p j.val) * u j.val)‖ ^ 2 ≤
          (Real.sqrt (q p N) * ‖u‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (q_pos p N).le, norm_sq_eq_tsum, ← tsum_mul_left]
        calc ∑ j : Fin N, ‖Real.sqrt (q p j.val) * u j.val‖ ^ 2
            = ∑ j : Fin N, q p j.val * (u j.val) ^ 2 :=
              Finset.sum_congr rfl fun j _ => by
                rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (q_pos p j.val).le]
          _ ≤ ∑ j : Fin N, q p N * (u j.val) ^ 2 :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_right (q_mono p j.isLt.le) (sq_nonneg _)
          _ = ∑ j ∈ Finset.range N, q p N * (u j) ^ 2 :=
              Fin.sum_univ_eq_sum_range (fun j => q p N * (u j) ^ 2) N
          _ ≤ ∑' j : ℕ, q p N * (u j) ^ 2 :=
              ((summable_sq u).mul_left (q p N)).sum_le_tsum (Finset.range N) fun _ _ =>
                mul_nonneg (q_pos p N).le (sq_nonneg _)
      exact le_of_sq_le_sq hsq (by positivity)

private lemma normS2FinCLM_sq_eq (p : Model) (N : ℕ) (u : X) :
    ‖normS2FinCLM p N u‖ ^ 2 = ∑ j ∈ Finset.range N, q p j * (u j) ^ 2 := by
  change ‖WithLp.toLp 2 (fun j : Fin N => Real.sqrt (q p j.val) * u j.val)‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ j : Fin N, ‖Real.sqrt (q p j.val) * u j.val‖ ^ 2
      = ∑ j : Fin N, q p j.val * (u j.val) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by
          rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (q_pos p j.val).le]
    _ = ∑ j ∈ Finset.range N, q p j * (u j) ^ 2 :=
        Fin.sum_univ_eq_sum_range (fun j => q p j * (u j) ^ 2) N

private lemma normS2FinCLM_le_normS2 (p : Model) (N : ℕ) {u : X}
    (hs : Summable fun j : ℕ => q p j * (u j) ^ 2) :
    ‖normS2FinCLM p N u‖ ≤ normS p 2 u := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [normS2FinCLM_sq_eq]
  have heq : (fun j : ℕ => q p j ^ ((2 : ℝ) - 1) * (u j) ^ 2) = fun j : ℕ => q p j * (u j) ^ 2 :=
    funext fun _ => by norm_num
  rw [heq]
  exact hs.sum_le_tsum (Finset.range N) fun j _ => mul_nonneg (q_pos p j).le (sq_nonneg _)

private lemma normS2_sq_eq {p : Model} {u : X} :
    (normS p 2 u) ^ 2 = ∑' j : ℕ, q p j * (u j) ^ 2 := by
  unfold normS
  have hrew : (fun j : ℕ => q p j ^ ((2 : ℝ) - 1) * (u j) ^ 2) = fun j : ℕ => q p j * (u j) ^ 2 :=
    funext fun _ => by norm_num
  rw [hrew, Real.sq_sqrt (tsum_nonneg fun j => mul_nonneg (q_pos p j).le (sq_nonneg _))]

private lemma normS2_of_fin_bound {p : Model} {u : X} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ N : ℕ, ‖normS2FinCLM p N u‖ ≤ B) :
    Summable (fun j : ℕ => q p j * (u j) ^ 2) ∧ normS p 2 u ≤ B := by
  have hsum : ∀ N : ℕ, ∑ j ∈ Finset.range N, q p j * (u j) ^ 2 ≤ B ^ 2 := fun N => by
    rw [← normS2FinCLM_sq_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h N) 2
  have hs : Summable fun j : ℕ => q p j * (u j) ^ 2 :=
    summable_of_sum_range_le (fun j => mul_nonneg (q_pos p j).le (sq_nonneg _)) hsum
  refine ⟨hs, ?_⟩
  have heq : (fun j : ℕ => q p j ^ ((2 : ℝ) - 1) * (u j) ^ 2) = fun j : ℕ => q p j * (u j) ^ 2 :=
    funext fun _ => by norm_num
  unfold normS; rw [heq]
  exact Real.sqrt_le_iff.mpr ⟨hB, hs.tsum_le_of_sum_range_le hsum⟩

private lemma integral_one_add_inv_sqrt_eq {d s t : ℝ} (hd : 0 < d) (hst : s ≤ t) :
    ∫ r in s..t, (1 + (d * (t - r)) ^ (-(1 / 2 : ℝ))) =
      (t - s) + 2 * Real.sqrt (t - s) / Real.sqrt d := by
  by_cases heq : s = t
  · subst heq; simp
  have hlt : s < t := lt_of_le_of_ne hst heq
  have hi1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume s t := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun r : ℝ => (d * (t - r)) ^ (-(1 / 2 : ℝ))) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    have hrew : ∀ r ∈ Ioc s t,
        (d * (t - r)) ^ (-(1 / 2 : ℝ)) = d ^ (-(1 / 2 : ℝ)) * (t - r) ^ ((1 / 2 : ℝ) - 1) := by
      intro r hr; rw [Real.mul_rpow hd.le (sub_nonneg.mpr hr.2)]; congr 2; norm_num
    rw [integrableOn_congr_fun hrew measurableSet_Ioc]
    exact (integrableOn_sub_rpow_neg' hlt (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  congr 1
  have hIoo : ∫ r in s..t, (d * (t - r)) ^ (-(1 / 2 : ℝ)) =
      d ^ (-(1 / 2 : ℝ)) * ∫ r in s..t, (t - r) ^ (-(1 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hst,
      intervalIntegral.integral_of_le hst, ← integral_Ioo_eq_Ioc', ← integral_Ioo_eq_Ioc']
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr => by
      rw [Real.mul_rpow hd.le (sub_pos.mpr hr.2).le]
  rw [hIoo]
  have hsub : ∫ r in s..t, (t - r) ^ (-(1 / 2 : ℝ)) = ∫ u in (0 : ℝ)..(t - s), u ^ (-(1 / 2 : ℝ)) := by
    simpa [sub_self] using intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) t (a := s) (b := t)
  rw [hsub, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, Real.zero_rpow (by norm_num), sub_zero,
    ← Real.sqrt_eq_rpow, Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow]
  ring

/-- Rank-uniform `X²` (`H²`) parabolic smoothing bound for mild solutions. -/
theorem mild_normS2_bound :
    ∃ C₂ > (0 : ℝ), ∀ {p : Model} {n : ℕ} {d s T M : ℝ} {y₀ : X} {b y : ℝ → X},
      0 < d → s < T → 0 ≤ M →
      mild p n d s (Icc s T) y₀ b y →
      ContinuousOn b (Icc s T) →
      (∀ r ∈ Icc s T, ‖b r‖ ≤ M) →
      ∀ t ∈ Ioc s T,
        Summable (fun j : ℕ => q p j * (y t j) ^ 2) ∧
        normS p 2 (y t) ≤ C₂ * ((1 + (d * (t - s)) ^ (-(1 / 2 : ℝ))) * ‖y₀‖ +
          ((t - s) + 2 * Real.sqrt (t - s) / Real.sqrt d) * M) := by
  obtain ⟨C₂, hC₂, hsmoo⟩ := normS_heat_smooth (r := 1) zero_le_one
  refine ⟨C₂, hC₂, fun {p n d s T M y₀ b y} hd _hsT hM hm _hbc hbd t ht => ?_⟩
  have hts : 0 < t - s := sub_pos.mpr ht.1
  have hs1 : ∀ u : X, Summable (fun j : ℕ => q p j ^ ((1 : ℝ) - 1) * (u j) ^ 2) := fun u => by
    simpa [sub_self, Real.rpow_zero, one_mul] using summable_sq u
  have h0_s : Summable (fun j : ℕ => q p j * (heat p (d * (t - s)) y₀ j) ^ 2) ∧
      normS p 2 (heat p (d * (t - s)) y₀) ≤ C₂ * (1 + (d * (t - s)) ^ (-(1 / 2 : ℝ))) * ‖y₀‖ := by
    have h := hsmoo p (d * (t - s)) (mul_pos hd hts) 1 y₀ (hs1 y₀)
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num, normS_one, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, show (1 : ℝ) / 2 = 1 / 2 by norm_num] using h
  refine normS2_of_fin_bound (by positivity) fun N => ?_
  obtain ⟨_, hi, heq⟩ := hm.2.2 t ⟨ht.1.le, ht.2⟩
  rw [heq, map_add]
  refine (norm_add_le _ _).trans ?_
  have hterm1 : ‖normS2FinCLM p N (heat p (d * (t - s)) y₀)‖ ≤
      C₂ * (1 + (d * (t - s)) ^ (-(1 / 2 : ℝ))) * ‖y₀‖ :=
    (normS2FinCLM_le_normS2 p N h0_s.1).trans h0_s.2
  have hterm2 : ‖normS2FinCLM p N (∫ r in s..t, heat p (d * (t - r)) (b r))‖ ≤
      C₂ * ((t - s) + 2 * Real.sqrt (t - s) / Real.sqrt d) * M := by
    rw [← (normS2FinCLM p N).intervalIntegral_comp_comm hi]
    have hi_norm : IntervalIntegrable (fun r => ‖normS2FinCLM p N (heat p (d * (t - r)) (b r))‖) volume s t :=
      (intervalIntegrable_clm_comp (normS2FinCLM p N) hi).norm
    have hi_dom : IntervalIntegrable (fun r => C₂ * M * (1 + (d * (t - r)) ^ (-(1 / 2 : ℝ)))) volume s t := by
      have hi2 : IntervalIntegrable (fun r : ℝ => (d * (t - r)) ^ (-(1 / 2 : ℝ))) volume s t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
        have hrew : ∀ r ∈ Ioc s t,
            (d * (t - r)) ^ (-(1 / 2 : ℝ)) = d ^ (-(1 / 2 : ℝ)) * (t - r) ^ ((1 / 2 : ℝ) - 1) := by
          intro r hr; rw [Real.mul_rpow hd.le (sub_nonneg.mpr hr.2)]; congr 2; norm_num
        rw [integrableOn_congr_fun hrew measurableSet_Ioc]
        exact (integrableOn_sub_rpow_neg' ht.1 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
      exact (intervalIntegrable_const.add hi2).const_mul (C₂ * M)
    have hpt_bd : ∫ r in s..t, ‖normS2FinCLM p N (heat p (d * (t - r)) (b r))‖ ≤
        ∫ r in s..t, C₂ * M * (1 + (d * (t - r)) ^ (-(1 / 2 : ℝ))) := by
      rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
        ← integral_Ioo_eq_Ioc', ← integral_Ioo_eq_Ioc']
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hi_norm |>.mono_set Ioo_subset_Ioc_self)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hi_dom |>.mono_set Ioo_subset_Ioc_self)
        measurableSet_Ioo fun r hr => ?_
      have htr : 0 < t - r := sub_pos.mpr hr.2
      have h' : Summable (fun j : ℕ => q p j * (heat p (d * (t - r)) (b r) j) ^ 2) ∧
          normS p 2 (heat p (d * (t - r)) (b r)) ≤ C₂ * (1 + (d * (t - r)) ^ (-(1 / 2 : ℝ))) * ‖b r‖ := by
        simpa only [show (1 : ℝ) + 1 = 2 by norm_num, normS_one, show (2 : ℝ) - 1 = 1 by norm_num,
          Real.rpow_one, show (1 : ℝ) / 2 = 1 / 2 by norm_num] using
          hsmoo p (d * (t - r)) (mul_pos hd htr) 1 (b r) (hs1 (b r))
      calc ‖normS2FinCLM p N (heat p (d * (t - r)) (b r))‖
          ≤ normS p 2 (heat p (d * (t - r)) (b r)) := normS2FinCLM_le_normS2 p N h'.1
        _ ≤ C₂ * (1 + (d * (t - r)) ^ (-(1 / 2 : ℝ))) * M :=
            h'.2.trans (mul_le_mul_of_nonneg_left (hbd r ⟨hr.1.le, hr.2.le.trans ht.2⟩) (by positivity))
        _ = C₂ * M * (1 + (d * (t - r)) ^ (-(1 / 2 : ℝ))) := by ring
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1.le).trans (hpt_bd.trans_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_one_add_inv_sqrt_eq hd ht.1.le]; ring
  linarith

/-! ### 2. `X²` (`H²`) composition bound for `G^ε` (2 IBPs + Bessel) -/

private lemma sinMode_endpoints' (p : Model) (hL : 0 < p.L) (j : ℕ) :
    sinMode p j (-(p.L / 2)) = 0 ∧ sinMode p j (p.L / 2) = 0 := by
  constructor
  · unfold sinMode; split_ifs with hj
    · rfl
    · rw [show (j : ℝ) * Real.pi * (-(p.L / 2) + p.L / 2) / p.L = 0 by ring, Real.sin_zero, mul_zero]
  · unfold sinMode; split_ifs with hj
    · rfl
    · rw [show (j : ℝ) * Real.pi * (p.L / 2 + p.L / 2) / p.L = (j : ℝ) * Real.pi by
        field_simp [hL.ne']; ring, Real.sin_nat_mul_pi, mul_zero]

private lemma mode_abs_le' (p : Model) (j : ℕ) (x : ℝ) : |mode p j x| ≤ Real.sqrt 2 := by
  unfold mode; split_ifs
  · rw [abs_one]; exact Real.one_le_sqrt.mpr (by norm_num)
  · rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)

private lemma sinMode_abs_le' (p : Model) (j : ℕ) (x : ℝ) : |sinMode p j x| ≤ Real.sqrt 2 := by
  unfold sinMode; split_ifs
  · rw [abs_zero]; exact Real.sqrt_nonneg _
  · rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

private lemma mode_sq_eq {p : Model} (hL : 0 < p.L) (j : ℕ) :
    ∫ x in -(p.L / 2)..(p.L / 2), mode p j x * mode p j x = p.L := by
  have ho := integral_mode_mul_mode hL j j; rw [ite_eq_left rfl] at ho
  have := congrArg (· * p.L) ho; simpa [div_mul_cancel₀ _ hL.ne'] using this

private lemma mode_orth_eq {p : Model} (hL : 0 < p.L) {j k : ℕ} (hjk : j ≠ k) :
    ∫ x in -(p.L / 2)..(p.L / 2), mode p j x * mode p k x = 0 := by
  have ho := integral_mode_mul_mode hL j k; rw [ite_eq_right hjk] at ho
  have := congrArg (· * p.L) ho; simpa [div_mul_cancel₀ _ hL.ne'] using this

private lemma bessel_mode_le' {p : Model} (hL : 0 < p.L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-(p.L / 2)) (p.L / 2))) (M : ℕ) :
    ∑ j ∈ Finset.range M, ((∫ x in -(p.L / 2)..(p.L / 2), f x * mode p j x) / p.L) ^ 2 ≤
      (∫ x in -(p.L / 2)..(p.L / 2), (f x) ^ 2) / p.L := by
  let c : ℕ → ℝ := fun j => (∫ x in -(p.L / 2)..(p.L / 2), f x * mode p j x) / p.L
  let S : ℝ → ℝ := fun x => ∑ j ∈ Finset.range M, c j * mode p j x
  have hS_cont : Continuous S := continuous_finset_sum' _ fun j _ =>
    continuous_const.mul (continuous_mode p j)
  have hnn : 0 ≤ ∫ x in -(p.L / 2)..(p.L / 2), (f x - S x) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hFS : (∫ x in -(p.L / 2)..(p.L / 2), f x * S x) = p.L * ∑ j ∈ Finset.range M, (c j) ^ 2 := by
    have hrew : (fun x => f x * S x) = fun x => ∑ j ∈ Finset.range M, c j * (f x * mode p j x) :=
      funext fun x => by dsimp only [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, intervalIntegral_finset_sum' (f := fun j x => c j * (f x * mode p j x)) _ fun j _ =>
      (continuousOn_const.mul (hf.mul (continuous_mode p j).continuousOn)).intervalIntegrable_of_Icc (by linarith)]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]; dsimp only [c]; field_simp [hL.ne']
  have hSS : (∫ x in -(p.L / 2)..(p.L / 2), (S x) ^ 2) = p.L * ∑ j ∈ Finset.range M, (c j) ^ 2 := by
    have hrew : (fun x => (S x) ^ 2) = fun x =>
        ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M, (c j * c k) * (mode p j x * mode p k x) :=
      funext fun x => by
        dsimp only [S]; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, intervalIntegral_finset_sum'
      (f := fun j x => ∑ k ∈ Finset.range M, (c j * c k) * (mode p j x * mode p k x)) _ fun j _ =>
      (continuous_finset_sum' _ fun k _ => continuous_const.mul
        ((continuous_mode p j).mul (continuous_mode p k))).intervalIntegrable _ _]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
    rw [intervalIntegral_finset_sum'
      (f := fun k x => (c j * c k) * (mode p j x * mode p k x)) _ fun k _ =>
      (continuous_const.mul ((continuous_mode p j).mul (continuous_mode p k))).intervalIntegrable _ _]
    rw [Finset.sum_eq_single j]
    · rw [intervalIntegral.integral_const_mul, mode_sq_eq hL j]; ring
    · intro k _ hk; rw [intervalIntegral.integral_const_mul, mode_orth_eq hL hk.symm, mul_zero]
    · intro h; exact absurd hj h
  have hexp : (∫ x in -(p.L / 2)..(p.L / 2), (f x - S x) ^ 2) =
      (∫ x in -(p.L / 2)..(p.L / 2), (f x) ^ 2) - p.L * ∑ j ∈ Finset.range M, (c j) ^ 2 := by
    have hiF2 : IntervalIntegrable (fun x => (f x) ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
      (hf.pow 2).intervalIntegrable_of_Icc (by linarith)
    have hiFS : IntervalIntegrable (fun x => 2 * (f x * S x)) volume (-(p.L / 2)) (p.L / 2) :=
      (continuousOn_const.mul (hf.mul hS_cont.continuousOn)).intervalIntegrable_of_Icc (by linarith)
    have hiS2 : IntervalIntegrable (fun x => (S x) ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
      (hS_cont.pow 2).intervalIntegrable _ _
    have hrew : (fun x => (f x - S x) ^ 2) = fun x => (f x) ^ 2 - 2 * (f x * S x) + (S x) ^ 2 :=
      funext fun _ => by ring
    rw [hrew, intervalIntegral.integral_add (hiF2.sub hiFS) hiS2,
      intervalIntegral.integral_sub hiF2 hiFS, intervalIntegral.integral_const_mul, hFS, hSS]
    ring
  rw [hexp] at hnn
  exact (le_div_iff₀ hL).mpr (by linarith)

private lemma mu_mul_mode_ibp {p : Model} (hL : 0 < p.L) {f f' f'' : ℝ → ℝ}
    (h1 : ∀ x ∈ Icc (-(p.L / 2)) (p.L / 2), HasDerivAt f (f' x) x)
    (h2 : ∀ x ∈ Icc (-(p.L / 2)) (p.L / 2), HasDerivAt f' (f'' x) x)
    (hf'_c : ContinuousOn f' (Icc (-(p.L / 2)) (p.L / 2)))
    (hf''_c : ContinuousOn f'' (Icc (-(p.L / 2)) (p.L / 2)))
    (hlo : f' (-(p.L / 2)) = 0) (hhi : f' (p.L / 2) = 0) (j : ℕ) :
    μ p j * (∫ x in -(p.L / 2)..(p.L / 2), f x * mode p j x) =
      -(∫ x in -(p.L / 2)..(p.L / 2), f'' x * mode p j x) := by
  by_cases hj : j = 0
  · subst hj; rw [mu_zero, zero_mul]
    simp_rw [show ∀ x, mode p 0 x = 1 from fun _ => by simp [mode], mul_one]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => h2 x (by rwa [uIcc_of_le (by linarith)] at hx))
      (hf''_c.intervalIntegrable_of_Icc (by linarith))
    rw [hftc, hhi, hlo, sub_self, neg_zero]
  · set w_j : ℝ := (j : ℝ) * Real.pi / p.L
    have hw_pos : 0 < w_j := by positivity
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -(p.L / 2)) (b := p.L / 2)
      (u := f) (u' := f') (v := fun x => sinMode p j x / w_j) (v' := mode p j)
      (fun x hx => h1 x (by rwa [uIcc_of_le (by linarith)] at hx))
      (fun x _ => ((hasDerivAt_sinMode p j x).div_const w_j).congr_deriv
        (by dsimp only [w_j]; field_simp [hL.ne', Nat.cast_ne_zero.mpr hj, Real.pi_ne_zero]))
      (hf'_c.intervalIntegrable_of_Icc (by linarith))
      ((continuous_mode p j).intervalIntegrable _ _)
    obtain ⟨hs_lo, hs_hi⟩ := sinMode_endpoints' p hL j
    rw [hs_hi, hs_lo, zero_div, mul_zero, mul_zero, sub_self, zero_sub] at hibp1
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -(p.L / 2)) (b := p.L / 2)
      (u := f') (u' := f'') (v := fun x => -(mode p j x / w_j)) (v' := sinMode p j)
      (fun x hx => h2 x (by rwa [uIcc_of_le (by linarith)] at hx))
      (fun x _ => (((hasDerivAt_mode p j x).div_const w_j).neg).congr_deriv
        (by dsimp only [w_j]; field_simp [hL.ne', Nat.cast_ne_zero.mpr hj, Real.pi_ne_zero]))
      (hf''_c.intervalIntegrable_of_Icc (by linarith))
      ((continuous_sinMode p j).intervalIntegrable _ _)
    rw [hhi, hlo, zero_mul, zero_mul, sub_self, zero_sub] at hibp2
    have h1' : ∫ x in -(p.L / 2)..(p.L / 2), f x * mode p j x =
        -(1 / w_j) * ∫ x in -(p.L / 2)..(p.L / 2), f' x * sinMode p j x := by
      rw [hibp1]
      have : (fun x => f' x * (sinMode p j x / w_j)) = fun x => (1 / w_j) * (f' x * sinMode p j x) :=
        funext fun _ => by ring
      rw [this, intervalIntegral.integral_const_mul]; ring
    have h2' : ∫ x in -(p.L / 2)..(p.L / 2), f' x * sinMode p j x =
        (1 / w_j) * ∫ x in -(p.L / 2)..(p.L / 2), f'' x * mode p j x := by
      rw [hibp2]
      have : (fun x => f'' x * -(mode p j x / w_j)) = fun x => -(1 / w_j) * (f'' x * mode p j x) :=
        funext fun _ => by ring
      rw [this, intervalIntegral.integral_const_mul]; ring
    rw [show μ p j = w_j ^ 2 from rfl, h1', h2']; field_simp [hw_pos.ne']

private lemma value_proj_d1_d2_bounds {p : Model} (hL : 0 < p.L) (u : X) {N : ℕ} (hN : 1 ≤ N)
    (hs : Summable fun j : ℕ => q p j * (u j) ^ 2) :
    let u' : ℝ → ℝ := fun x => ∑ j ∈ Finset.range N, -((j : ℝ) * Real.pi / p.L) * coef p u j * sinMode p j x
    let u'' : ℝ → ℝ := fun x => ∑ j ∈ Finset.range N, -μ p j * coef p u j * mode p j x
    let C_s : ℝ := Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)
    (∀ x, HasDerivAt (value p (proj N u)) (u' x) x) ∧
    (∀ x, HasDerivAt u' (u'' x) x) ∧
    u' (-(p.L / 2)) = 0 ∧ u' (p.L / 2) = 0 ∧
    (∀ x, |u' x| ≤ C_s * normS p 2 u) ∧
    (∫ x in -(p.L / 2)..(p.L / 2), (u'' x) ^ 2) / p.L ≤ (normS p 2 u) ^ 2 := by
  intro u' u'' C_s
  refine ⟨fun x => by
    rw [funext (value_proj_eq p u hN)]
    exact (HasDerivAt.fun_sum (u := Finset.range N) fun j _ =>
      (hasDerivAt_mode p j x).const_mul (coef p u j)).congr_deriv
      (Finset.sum_congr rfl fun _ _ => by ring),
    fun x => (HasDerivAt.fun_sum (u := Finset.range N) fun j _ =>
      (hasDerivAt_sinMode p j x).const_mul (-((j : ℝ) * Real.pi / p.L) * coef p u j)).congr_deriv
      (Finset.sum_congr rfl fun j _ => by
        show _ = -(((j : ℝ) * Real.pi / p.L) ^ 2) * coef p u j * mode p j x; ring),
    Finset.sum_eq_zero fun j _ => by rw [(sinMode_endpoints' p hL j).1, mul_zero],
    Finset.sum_eq_zero fun j _ => by rw [(sinMode_endpoints' p hL j).2, mul_zero],
    fun x => ?_, ?_⟩
  · have htri : |u' x| ≤ Real.sqrt 2 * ∑ j ∈ Finset.range N, (q p j)⁻¹ ^ (1 / 2 : ℝ) * (Real.sqrt (q p j) * |u j|) := by
      have h1 : |u' x| ≤ ∑ j ∈ Finset.range N, |-((j : ℝ) * Real.pi / p.L) * coef p u j * sinMode p j x| :=
        Finset.abs_sum_le_sum_abs _ _
      refine h1.trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      have hsm := sinMode_abs_le' p j x
      have hμ_le : (j : ℝ) * Real.pi / p.L ≤ Real.sqrt (q p j) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (j : ℝ) * Real.pi / p.L)]
        exact Real.sqrt_le_sqrt (by change μ p j ≤ 1 + μ p j; linarith)
      have hc_eq : |coef p u j| = |u j| / Real.sqrt (q p j) := by
        dsimp only [coef]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (q_pos p j))]
      have hterm : (j : ℝ) * Real.pi / p.L * (|u j| / Real.sqrt (q p j)) ≤
          (q p j)⁻¹ ^ (1 / 2 : ℝ) * (Real.sqrt (q p j) * |u j|) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_inv]
        have hq : 0 < Real.sqrt (q p j) := Real.sqrt_pos.mpr (q_pos p j)
        have hcancel : (Real.sqrt (q p j))⁻¹ * (Real.sqrt (q p j) * |u j|) = |u j| := by field_simp [hq.ne']
        rw [hcancel]
        exact (mul_le_mul_of_nonneg_right hμ_le (by positivity)).trans_eq (by field_simp [hq.ne'])
      calc |-((j : ℝ) * Real.pi / p.L) * coef p u j * sinMode p j x|
          = (j : ℝ) * Real.pi / p.L * (|u j| / Real.sqrt (q p j)) * |sinMode p j x| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) * Real.pi / p.L), hc_eq]
        _ ≤ (j : ℝ) * Real.pi / p.L * (|u j| / Real.sqrt (q p j)) * Real.sqrt 2 :=
            mul_le_mul_of_nonneg_left hsm (by positivity)
        _ ≤ Real.sqrt 2 * ((q p j)⁻¹ ^ (1 / 2 : ℝ) * (Real.sqrt (q p j) * |u j|)) := by
            linarith [mul_le_mul_of_nonneg_right hterm (Real.sqrt_nonneg 2)]
    refine htri.trans ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun j => (q p j)⁻¹ ^ (1 / 2 : ℝ)) (fun j => Real.sqrt (q p j) * |u j|)
    have h1 : ∑ j ∈ Finset.range N, ((q p j)⁻¹ ^ (1 / 2 : ℝ)) ^ 2 ≤ ∑' j : ℕ, (q p j)⁻¹ := by
      have heq : ∑ j ∈ Finset.range N, ((q p j)⁻¹ ^ (1 / 2 : ℝ)) ^ 2 = ∑ j ∈ Finset.range N, (q p j)⁻¹ :=
        Finset.sum_congr rfl fun j _ => by
          rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (inv_nonneg.mpr (q_pos p j).le)]
      rw [heq]; exact (summable_inv_q hL).sum_le_tsum (Finset.range N) fun j _ => inv_nonneg.mpr (q_pos p j).le
    have h2 : ∑ j ∈ Finset.range N, (Real.sqrt (q p j) * |u j|) ^ 2 ≤ (normS p 2 u) ^ 2 := by
      rw [normS2_sq_eq]
      have heq : ∑ j ∈ Finset.range N, (Real.sqrt (q p j) * |u j|) ^ 2 = ∑ j ∈ Finset.range N, q p j * (u j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (q_pos p j).le, sq_abs]
      rw [heq]; exact hs.sum_le_tsum (Finset.range N) fun j _ => mul_nonneg (q_pos p j).le (sq_nonneg _)
    have hsq : (∑ j ∈ Finset.range N, (q p j)⁻¹ ^ (1 / 2 : ℝ) * (Real.sqrt (q p j) * |u j|)) ^ 2 ≤
        (Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * normS p 2 u) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun j => inv_nonneg.mpr (q_pos p j).le)]
      exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (tsum_nonneg fun j => inv_nonneg.mpr (q_pos p j).le))
    have hle := le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    exact (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg 2)).trans_eq (by dsimp only [C_s]; ring)
  · let c : ℕ → ℝ := fun j => -μ p j * coef p u j
    have hrew : (fun x => (u'' x) ^ 2) = fun x =>
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (c j * c k) * (mode p j x * mode p k x) :=
      funext fun x => by
        dsimp only [u'', c]; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, intervalIntegral_finset_sum'
      (f := fun j x => ∑ k ∈ Finset.range N, (c j * c k) * (mode p j x * mode p k x)) _ fun j _ =>
      (continuous_finset_sum' _ fun k _ => continuous_const.mul
        ((continuous_mode p j).mul (continuous_mode p k))).intervalIntegrable _ _]
    have hcalc : (∑ j ∈ Finset.range N, ∫ x in -(p.L / 2)..(p.L / 2),
        ∑ k ∈ Finset.range N, (c j * c k) * (mode p j x * mode p k x)) / p.L =
        ∑ j ∈ Finset.range N, (c j) ^ 2 := by
      have h1 : ∀ j ∈ Finset.range N, (∫ x in -(p.L / 2)..(p.L / 2),
          ∑ k ∈ Finset.range N, (c j * c k) * (mode p j x * mode p k x)) = p.L * (c j) ^ 2 := by
        intro j hj
        rw [intervalIntegral_finset_sum'
          (f := fun k x => (c j * c k) * (mode p j x * mode p k x)) _ fun k _ =>
          (continuous_const.mul ((continuous_mode p j).mul (continuous_mode p k))).intervalIntegrable _ _]
        rw [Finset.sum_eq_single j]
        · rw [intervalIntegral.integral_const_mul, mode_sq_eq hL j]; ring
        · intro k _ hk; rw [intervalIntegral.integral_const_mul, mode_orth_eq hL hk.symm, mul_zero]
        · intro h; exact absurd hj h
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, mul_div_cancel_left₀ _ hL.ne']
    rw [hcalc, normS2_sq_eq]
    refine (Finset.sum_le_sum fun j _ => ?_).trans (hs.sum_le_tsum (Finset.range N) fun j _ =>
      mul_nonneg (q_pos p j).le (sq_nonneg _))
    dsimp only [c, coef]
    rw [mul_pow, neg_sq, div_pow, Real.sq_sqrt (q_pos p j).le]
    have hq : 0 < q p j := q_pos p j
    have hμq : μ p j ≤ q p j := by change μ p j ≤ 1 + μ p j; linarith
    have h1 : μ p j ^ 2 / q p j ≤ q p j := (div_le_iff₀ hq).mpr (by nlinarith [mu_nonneg p j])
    calc μ p j ^ 2 * ((u j) ^ 2 / q p j) = (μ p j ^ 2 / q p j) * (u j) ^ 2 := by ring
      _ ≤ q p j * (u j) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- Rank-uniform quadratic `X²` (`H²`) composition bound for `G p n e u v`. -/
private lemma tendsto_value_proj_unif' {p : Model} (hL : 0 < p.L) (u : X) :
    TendstoUniformly (fun N x => value p (proj N u) x) (value p u) atTop := by
  have hsum_pos : 0 < ∑' j : ℕ, (q p j)⁻¹ := by
    have := (summable_inv_q hL).le_tsum 0 fun _ _ => inv_nonneg.mpr (q_pos p _).le
    simp only [q_zero, inv_one] at this; linarith
  set K := Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)
  have hK : 0 < K := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr hsum_pos)
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_proj u) (ε / K) (div_pos hε hK)
  refine eventually_atTop.mpr ⟨N₀, fun N hN x => ?_⟩
  have hv := value_add hL (u - proj N u) (proj N u) x
  rw [sub_add_cancel] at hv
  rw [Real.dist_eq, show value p u x - value p (proj N u) x = value p (u - proj N u) x by linarith]
  have hd : ‖u - proj N u‖ < ε / K := by simpa [dist_comm, dist_eq_norm] using hN₀ N hN
  exact (value_abs_le hL _ x).trans_lt ((mul_lt_mul_of_pos_left hd hK).trans_eq (mul_div_cancel₀ _ hK.ne'))

private lemma quad_H2_combine {M₁ M₂ C_s C_d x y : ℝ} (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (_hCs : 0 ≤ C_s) (hCd : 4 * M₂ * C_s ^ 2 + 2 * M₁ ≤ C_d) :
    2 * (M₂ * C_s ^ 2 * (x + y) ^ 2) ^ 2 + 2 * M₁ ^ 2 * (x ^ 2 + y ^ 2) ≤
      (C_d * (1 + x ^ 2 + y ^ 2)) ^ 2 := by
  set Z := x ^ 2 + y ^ 2
  have hZ : 0 ≤ Z := by positivity
  have hxy : (x + y) ^ 2 ≤ 2 * Z := by dsimp only [Z]; linarith [sq_nonneg (x - y)]
  have h1 : 2 * (M₂ * C_s ^ 2 * (x + y) ^ 2) ^ 2 ≤ (4 * M₂ * C_s ^ 2 * (1 + Z)) ^ 2 := by
    have hA : M₂ * C_s ^ 2 * (x + y) ^ 2 ≤ 2 * M₂ * C_s ^ 2 * (1 + Z) := by
      have : (x + y) ^ 2 ≤ 2 * (1 + Z) := by linarith
      exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)
    have hAsq := pow_le_pow_left₀ (by positivity) hA 2
    calc 2 * (M₂ * C_s ^ 2 * (x + y) ^ 2) ^ 2
        ≤ 2 * (2 * M₂ * C_s ^ 2 * (1 + Z)) ^ 2 := by linarith
      _ = 8 * (M₂ * C_s ^ 2 * (1 + Z)) ^ 2 := by ring
      _ ≤ 16 * (M₂ * C_s ^ 2 * (1 + Z)) ^ 2 := by linarith [sq_nonneg (M₂ * C_s ^ 2 * (1 + Z))]
      _ = (4 * M₂ * C_s ^ 2 * (1 + Z)) ^ 2 := by ring
  have h2 : 2 * M₁ ^ 2 * Z ≤ (2 * M₁ * (1 + Z)) ^ 2 := by
    have : Z ≤ 2 * (1 + Z) ^ 2 := by nlinarith
    calc 2 * M₁ ^ 2 * Z ≤ 2 * M₁ ^ 2 * (2 * (1 + Z) ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = (2 * M₁ * (1 + Z)) ^ 2 := by ring
  have hsum : (4 * M₂ * C_s ^ 2 * (1 + Z)) ^ 2 + (2 * M₁ * (1 + Z)) ^ 2 ≤
      ((4 * M₂ * C_s ^ 2 + 2 * M₁) * (1 + Z)) ^ 2 := by
    have : 0 ≤ 2 * (4 * M₂ * C_s ^ 2 * (1 + Z)) * (2 * M₁ * (1 + Z)) := by positivity
    linarith [show ((4 * M₂ * C_s ^ 2 + 2 * M₁) * (1 + Z)) ^ 2 =
      (4 * M₂ * C_s ^ 2 * (1 + Z)) ^ 2 + (2 * M₁ * (1 + Z)) ^ 2 +
      2 * (4 * M₂ * C_s ^ 2 * (1 + Z)) * (2 * M₁ * (1 + Z)) by ring]
  have hmono : ((4 * M₂ * C_s ^ 2 + 2 * M₁) * (1 + Z)) ^ 2 ≤ (C_d * (1 + Z)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hCd (by positivity)) 2
  have hZ_eq : 1 + Z = 1 + x ^ 2 + y ^ 2 := by dsimp only [Z]; ring
  rw [← hZ_eq]; linarith

theorem G_normS2_bound {p : Model} (ip : IncomingParams p) (ha : admissible p) :
    ∃ r_G2 > (0 : ℝ), r_G2 ≤ ip.R_inc ∧ ∃ e_G2 > (0 : ℝ), e_G2 ≤ ip.e_safe ∧
    ∃ C_G2 > (0 : ℝ), ∀ (n : ℕ) (e : ℝ) (u v : X),
      e ∈ Icc 0 e_G2 → ‖u‖ < r_G2 → ‖v‖ < r_G2 →
      Summable (fun j : ℕ => q p j * (u j) ^ 2) →
      Summable (fun j : ℕ => q p j * (v j) ^ 2) →
      Summable (fun j : ℕ => q p j * (G p n e u v j) ^ 2) ∧
      normS p 2 (G p n e u v) ≤ C_G2 * (1 + (normS p 2 u) ^ 2 + (normS p 2 v) ^ 2) := by
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  obtain ⟨_, _, _, _, hev⟩ := ha
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set R_b := r₀ / 4
  have hR_b : 0 < R_b := by positivity
  let K : Set (ℝ × ℝ × ℝ) := Icc (-R_b) R_b ×ˢ (Icc (-R_b) R_b ×ˢ Icc (-R_b) R_b)
  have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_reg : ∀ z ∈ K, regular p z := fun z hz =>
    (hball (by
      rw [dist_zero_right]; change max |z.1| (max |z.2.1| |z.2.2|) < r₀
      exact max_lt (by have := abs_le.mpr hz.1; dsimp only [R_b] at this; linarith)
        (max_lt (by have := abs_le.mpr hz.2.1; dsimp only [R_b] at this; linarith)
          (by have := abs_le.mpr hz.2.2; dsimp only [R_b] at this; linarith)))).1
  have hK_ne : K.Nonempty := ⟨(0, 0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨z₀, _, hz₀⟩ := hK_cpt.exists_isMaxOn hK_ne
    (show ContinuousOn (fun z => |p.g z|) K from fun z hz => (hK_reg z hz).2.continuousAt.abs.continuousWithinAt)
  obtain ⟨z₁, _, hz₁⟩ := hK_cpt.exists_isMaxOn hK_ne
    (show ContinuousOn (fun z => ‖fderiv ℝ p.g z‖) K from fun z hz =>
      ((hK_reg z hz).2.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.norm.continuousWithinAt)
  obtain ⟨z₂, _, hz₂⟩ := hK_cpt.exists_isMaxOn hK_ne
    (show ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ p.g) z‖) K from fun z hz =>
      (((hK_reg z hz).2.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).fderiv_right
        (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.norm.continuousWithinAt)
  set M₀ := |p.g z₀|
  set M₁ := ‖fderiv ℝ p.g z₁‖
  set M₂ := ‖fderiv ℝ (fderiv ℝ p.g) z₂‖
  set C_s := Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)
  have hC_s_pos : 0 < C_s := by
    have h0 : 0 < ∑' j : ℕ, (q p j)⁻¹ := by
      have := (summable_inv_q hL).le_tsum 0 fun _ _ => inv_nonneg.mpr (q_pos p _).le
      simp only [q_zero, inv_one] at this; linarith
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr h0)
  set r_G2 := min ip.R_inc (R_b / (2 * (C_s + 1)))
  set e_G2 := min ip.e_safe R_b
  have hr_G2 : 0 < r_G2 := lt_min ip.hR_inc_pos (by positivity)
  have he_G2 : 0 < e_G2 := lt_min ip.he_safe_pos hR_b
  set C_d := 4 * M₂ * C_s ^ 2 + 2 * M₁ + 1
  set C_G2 := Real.sqrt 3 * (1 + M₀ + C_d) + 1
  refine ⟨r_G2, hr_G2, min_le_left _ _, e_G2, he_G2, min_le_left _ _, C_G2, by positivity,
    fun n e u v he hu hv hsu hsv => ?_⟩
  have hval_in : ∀ (w : X), ‖w‖ < r_G2 → ∀ x, |value p w x| ≤ R_b := fun w hw x =>
    (value_abs_le hL w x).trans (by
      have h1 : ‖w‖ ≤ R_b / (2 * (C_s + 1)) := hw.le.trans (min_le_right _ _)
      have h2 : C_s * (R_b / (2 * (C_s + 1))) ≤ R_b / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hC_s_pos]
      nlinarith [hC_s_pos])
  have he_in : e ∈ Icc (-R_b) R_b := ⟨by linarith [he.1], he.2.trans (min_le_right _ _)⟩
  have hmem_K : ∀ x, (value p u x, value p v x, e) ∈ K := fun x =>
    ⟨abs_le.mp (hval_in u hu x), abs_le.mp (hval_in v hv x), he_in⟩
  have hmem_KN : ∀ N : ℕ, ∀ x, (value p (proj N u) x, value p (proj N v) x, e) ∈ K := fun N x =>
    ⟨abs_le.mp (hval_in (proj N u) (lt_of_le_of_lt (norm_proj_le N u) hu) x),
     abs_le.mp (hval_in (proj N v) (lt_of_le_of_lt (norm_proj_le N v) hv) x), he_in⟩
  let g_fn : ℝ → ℝ := fun x => p.g (value p u x, value p v x, e)
  have hc_g : Continuous g_fn := continuous_iff_continuousAt.mpr fun x =>
    ContinuousAt.comp (g := p.g) (f := fun y => (value p u y, value p v y, e))
      (hK_reg _ (hmem_K x)).2.continuousAt
      ((continuous_value hL u).continuousAt.prodMk ((continuous_value hL v).continuousAt.prodMk continuousAt_const))
  -- Bessel bound on `a_fn j = (∫ g_fn * mode_j) / L` (`L²` norm) and on `μ_j * a_fn j` (`H²` seminorm via 2 IBPs):
  let a_fn : ℕ → ℝ := fun j => (∫ x in -(p.L / 2)..(p.L / 2), g_fn x * mode p j x) / p.L
  have hL2_sum : ∀ M : ℕ, ∑ j ∈ Finset.range M, (a_fn j) ^ 2 ≤ M₀ ^ 2 := fun M =>
    (bessel_mode_le' hL hc_g.continuousOn M).trans (by
      calc (∫ x in -(p.L / 2)..(p.L / 2), (g_fn x) ^ 2) / p.L
          ≤ (∫ x in -(p.L / 2)..(p.L / 2), M₀ ^ 2) / p.L :=
            div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (by linarith)
              ((hc_g.pow 2).intervalIntegrable _ _) intervalIntegrable_const fun x _ => by
                have h0 : |g_fn x| ≤ M₀ := hz₀ (hmem_K x)
                have := pow_le_pow_left₀ (abs_nonneg _) h0 2
                rwa [sq_abs] at this) hL.le
        _ = M₀ ^ 2 := by
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show p.L / 2 - -(p.L / 2) = p.L by ring, mul_div_cancel_left₀ _ hL.ne'])
  have hH2_sum : ∀ M : ℕ, ∑ j ∈ Finset.range M, (μ p j * a_fn j) ^ 2 ≤
      (C_d * (1 + (normS p 2 u) ^ 2 + (normS p 2 v) ^ 2)) ^ 2 := fun M => by
    have hunif_u := tendsto_value_proj_unif' hL u
    have hunif_v := tendsto_value_proj_unif' hL v
    have hterm_t : ∀ j : ℕ, Tendsto
        (fun N : ℕ => (μ p j * ((∫ x in -(p.L / 2)..(p.L / 2),
          p.g (value p (proj N u) x, value p (proj N v) x, e) * mode p j x) / p.L)) ^ 2)
        atTop (𝓝 ((μ p j * a_fn j) ^ 2)) := fun j => by
      have hi : Tendsto (fun N : ℕ => ∫ x in -(p.L / 2)..(p.L / 2),
          p.g (value p (proj N u) x, value p (proj N v) x, e) * mode p j x)
          atTop (𝓝 (∫ x in -(p.L / 2)..(p.L / 2), g_fn x * mode p j x)) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ => M₀ * Real.sqrt 2) ?_ ?_ intervalIntegrable_const ?_
        · refine Eventually.of_forall fun N =>
            ((continuous_iff_continuousAt.mpr fun x =>
              ContinuousAt.comp (g := p.g) (f := fun y => (value p (proj N u) y, value p (proj N v) y, e))
                (hK_reg _ (hmem_KN N x)).2.continuousAt
                ((continuous_value hL (proj N u)).continuousAt.prodMk
                  ((continuous_value hL (proj N v)).continuousAt.prodMk continuousAt_const))).mul
              (continuous_mode p j)).aestronglyMeasurable
        · refine Eventually.of_forall fun N => ae_of_all _ fun x _ => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hz₀ (hmem_KN N x)) (mode_abs_le' p j x) (abs_nonneg _) (abs_nonneg _)
        · refine ae_of_all _ fun x _ => ?_
          have htu : Tendsto (fun N : ℕ => value p (proj N u) x) atTop (𝓝 (value p u x)) :=
            Metric.tendsto_atTop.mpr fun ε hε =>
              Filter.eventually_atTop.mp (((Metric.tendstoUniformly_iff.mp hunif_u) ε hε).mono fun N hN => by
                simpa [Real.dist_eq, abs_sub_comm] using hN x)
          have htv : Tendsto (fun N : ℕ => value p (proj N v) x) atTop (𝓝 (value p v x)) :=
            Metric.tendsto_atTop.mpr fun ε hε =>
              Filter.eventually_atTop.mp (((Metric.tendstoUniformly_iff.mp hunif_v) ε hε).mono fun N hN => by
                simpa [Real.dist_eq, abs_sub_comm] using hN x)
          exact ((hK_reg _ (hmem_K x)).2.continuousAt.tendsto.comp
            (htu.prodMk_nhds (htv.prodMk_nhds tendsto_const_nhds))).mul tendsto_const_nhds
      exact (((hi.div_const p.L).const_mul (μ p j)).pow 2)
    have hsum_t : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range M,
        (μ p j * ((∫ x in -(p.L / 2)..(p.L / 2),
          p.g (value p (proj N u) x, value p (proj N v) x, e) * mode p j x) / p.L)) ^ 2)
        atTop (𝓝 (∑ j ∈ Finset.range M, (μ p j * a_fn j) ^ 2)) := by
      induction M with
      | zero => simp
      | succ m ih => simpa [Finset.sum_range_succ] using ih.add (hterm_t m)
    refine le_of_tendsto hsum_t ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    obtain ⟨hu1, hu2, hu_lo, hu_hi, hu'_bd, hu''_L2⟩ := value_proj_d1_d2_bounds hL u hN hsu
    obtain ⟨hv1, hv2, hv_lo, hv_hi, hv'_bd, hv''_L2⟩ := value_proj_d1_d2_bounds hL v hN hsv
    let γ : ℝ → ℝ × ℝ × ℝ := fun x => (value p (proj N u) x, value p (proj N v) x, e)
    let γ' : ℝ → ℝ × ℝ × ℝ := fun x =>
      (∑ j ∈ Finset.range N, -((j : ℝ) * Real.pi / p.L) * coef p u j * sinMode p j x,
       ∑ j ∈ Finset.range N, -((j : ℝ) * Real.pi / p.L) * coef p v j * sinMode p j x, 0)
    let γ'' : ℝ → ℝ × ℝ × ℝ := fun x =>
      (∑ j ∈ Finset.range N, -μ p j * coef p u j * mode p j x,
       ∑ j ∈ Finset.range N, -μ p j * coef p v j * mode p j x, 0)
    have hγ1 : ∀ x, HasDerivAt γ (γ' x) x := fun x => (hu1 x).prodMk ((hv1 x).prodMk (hasDerivAt_const x e))
    have hγ2 : ∀ x, HasDerivAt γ' (γ'' x) x := fun x => (hu2 x).prodMk ((hv2 x).prodMk (hasDerivAt_const x 0))
    let fN : ℝ → ℝ := fun x => p.g (γ x)
    let fN' : ℝ → ℝ := fun x => fderiv ℝ p.g (γ x) (γ' x)
    let fN'' : ℝ → ℝ := fun x => fderiv ℝ (fderiv ℝ p.g) (γ x) (γ' x) (γ' x) + fderiv ℝ p.g (γ x) (γ'' x)
    have hf1 : ∀ x ∈ Icc (-(p.L / 2)) (p.L / 2), HasDerivAt fN (fN' x) x := fun x _ =>
      HasFDerivAt.comp_hasDerivAt (l := p.g) x ((hK_reg _ (hmem_KN N x)).2.differentiableAt (by simp)).hasFDerivAt (hγ1 x)
    have hf2 : ∀ x ∈ Icc (-(p.L / 2)) (p.L / 2), HasDerivAt fN' (fN'' x) x := fun x _ => by
      have hfr := ((hK_reg _ (hmem_KN N x)).2.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt (by simp)
      exact (HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ p.g) x hfr.hasFDerivAt (hγ1 x)).clm_apply (hγ2 x)
    have hc_γ : Continuous γ := continuous_iff_continuousAt.mpr fun x => (hγ1 x).continuousAt
    have hc_γ' : Continuous γ' := continuous_iff_continuousAt.mpr fun x => (hγ2 x).continuousAt
    have hc_γ'' : Continuous γ'' :=
      (continuous_finset_sum' _ fun j _ => continuous_const.mul (continuous_mode p j)).prodMk
        ((continuous_finset_sum' _ fun j _ => continuous_const.mul (continuous_mode p j)).prodMk continuous_const)
    have hc_f1 : Continuous fN' :=
      (continuous_iff_continuousAt.mpr fun x =>
        ContinuousAt.comp (g := fderiv ℝ p.g) (f := γ)
          ((hK_reg _ (hmem_KN N x)).2.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
          hc_γ.continuousAt).clm_apply hc_γ'
    have hc_f2 : Continuous fN'' :=
      (((continuous_iff_continuousAt.mpr fun x =>
        ContinuousAt.comp (g := fderiv ℝ (fderiv ℝ p.g)) (f := γ)
          (((hK_reg _ (hmem_KN N x)).2.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).fderiv_right
            (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt hc_γ.continuousAt).clm_apply hc_γ').clm_apply hc_γ').add
        ((continuous_iff_continuousAt.mpr fun x =>
          ContinuousAt.comp (g := fderiv ℝ p.g) (f := γ)
            ((hK_reg _ (hmem_KN N x)).2.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
            hc_γ.continuousAt).clm_apply hc_γ'')
    have hlo : fN' (-(p.L / 2)) = 0 := by
      have : γ' (-(p.L / 2)) = 0 := Prod.ext hu_lo (Prod.ext hv_lo rfl)
      simp [fN', this]
    have hhi : fN' (p.L / 2) = 0 := by
      have : γ' (p.L / 2) = 0 := Prod.ext hu_hi (Prod.ext hv_hi rfl)
      simp [fN', this]
    have hibp : ∑ j ∈ Finset.range M,
        (μ p j * ((∫ x in -(p.L / 2)..(p.L / 2), fN x * mode p j x) / p.L)) ^ 2 =
        ∑ j ∈ Finset.range M, ((∫ x in -(p.L / 2)..(p.L / 2), fN'' x * mode p j x) / p.L) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by
        rw [mul_div_assoc', mu_mul_mode_ibp hL hf1 hf2 hc_f1.continuousOn hc_f2.continuousOn hlo hhi j,
          neg_div, neg_sq]
    rw [hibp]
    refine (bessel_mode_le' hL hc_f2.continuousOn M).trans ?_
    set S2 := normS p 2 u + normS p 2 v
    set A := M₂ * C_s ^ 2 * S2 ^ 2
    have hpt : ∀ x, (fN'' x) ^ 2 ≤ 2 * A ^ 2 + 2 * M₁ ^ 2 * ‖γ'' x‖ ^ 2 := fun x => by
      have hγ'_n : ‖γ' x‖ ≤ C_s * S2 := by
        have hnu : 0 ≤ normS p 2 u := Real.sqrt_nonneg _
        have hnv : 0 ≤ normS p 2 v := Real.sqrt_nonneg _
        have hC_s_eq : Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) = C_s := rfl
        have h1 : ‖(γ' x).1‖ ≤ C_s * S2 :=
          (hu'_bd x).trans (by rw [hC_s_eq]; exact mul_le_mul_of_nonneg_left (by dsimp only [S2]; linarith) hC_s_pos.le)
        have h2 : ‖(γ' x).2.1‖ ≤ C_s * S2 :=
          (hv'_bd x).trans (by rw [hC_s_eq]; exact mul_le_mul_of_nonneg_left (by dsimp only [S2]; linarith) hC_s_pos.le)
        have h3 : ‖(γ' x).2.2‖ ≤ C_s * S2 := by
          change ‖(0 : ℝ)‖ ≤ C_s * S2; rw [norm_zero]; exact mul_nonneg hC_s_pos.le (add_nonneg hnu hnv)
        exact max_le h1 (max_le h2 h3)
      have ht1 : |fderiv ℝ (fderiv ℝ p.g) (γ x) (γ' x) (γ' x)| ≤ A := by
        have hM2_nn : 0 ≤ M₂ := norm_nonneg (fderiv ℝ (fderiv ℝ p.g) z₂)
        have hCS_nn : 0 ≤ C_s * S2 := mul_nonneg hC_s_pos.le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        calc _ ≤ ‖fderiv ℝ (fderiv ℝ p.g) (γ x)‖ * ‖γ' x‖ * ‖γ' x‖ :=
              ((fderiv ℝ (fderiv ℝ p.g) _ _).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ p.g) _).le_opNorm _) (norm_nonneg _))
          _ ≤ M₂ * (C_s * S2) * (C_s * S2) :=
              mul_le_mul (mul_le_mul (hz₂ (hmem_KN N x)) hγ'_n (norm_nonneg _) hM2_nn)
                hγ'_n (norm_nonneg _) (mul_nonneg hM2_nn hCS_nn)
          _ = A := by dsimp only [A]; ring
      have ht2 : |fderiv ℝ p.g (γ x) (γ'' x)| ≤ M₁ * ‖γ'' x‖ :=
        ((fderiv ℝ p.g _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hz₁ (hmem_KN N x)) (norm_nonneg _))
      have hsum : |fN'' x| ≤ A + M₁ * ‖γ'' x‖ := (abs_add_le _ _).trans (add_le_add ht1 ht2)
      have hsq : (fN'' x) ^ 2 ≤ (A + M₁ * ‖γ'' x‖) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hsum 2; rwa [sq_abs] at this
      nlinarith [sq_nonneg (A - M₁ * ‖γ'' x‖)]
    have hγ''_int : (∫ x in -(p.L / 2)..(p.L / 2), ‖γ'' x‖ ^ 2) / p.L ≤ (normS p 2 u) ^ 2 + (normS p 2 v) ^ 2 := by
      have hle_pt : ∀ x, ‖γ'' x‖ ^ 2 ≤ (∑ j ∈ Finset.range N, -μ p j * coef p u j * mode p j x) ^ 2 +
          (∑ j ∈ Finset.range N, -μ p j * coef p v j * mode p j x) ^ 2 := fun x => by
        set a := ∑ j ∈ Finset.range N, -μ p j * coef p u j * mode p j x
        set b := ∑ j ∈ Finset.range N, -μ p j * coef p v j * mode p j x
        have hnn : ‖γ'' x‖ = max |a| |b| := by
          change max |a| (max |b| |(0 : ℝ)|) = max |a| |b|
          rw [abs_zero, max_eq_left (abs_nonneg b)]
        rw [hnn]
        rcases le_total |a| |b| with h | h
        · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg a]
        · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg b]
      have hc1 : Continuous (fun x => (∑ j ∈ Finset.range N, -μ p j * coef p u j * mode p j x) ^ 2) :=
        (continuous_finset_sum' _ fun j _ => continuous_const.mul (continuous_mode p j)).pow 2
      have hc2 : Continuous (fun x => (∑ j ∈ Finset.range N, -μ p j * coef p v j * mode p j x) ^ 2) :=
        (continuous_finset_sum' _ fun j _ => continuous_const.mul (continuous_mode p j)).pow 2
      have hi_g0 : IntervalIntegrable (fun x => ‖γ'' x‖ ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
        (hc_γ''.norm.pow 2).intervalIntegrable (μ := volume) _ _
      have hi_c1 : IntervalIntegrable (fun x => (∑ j ∈ Finset.range N, -μ p j * coef p u j * mode p j x) ^ 2)
          volume (-(p.L / 2)) (p.L / 2) := hc1.intervalIntegrable (μ := volume) _ _
      have hi_c2 : IntervalIntegrable (fun x => (∑ j ∈ Finset.range N, -μ p j * coef p v j * mode p j x) ^ 2)
          volume (-(p.L / 2)) (p.L / 2) := hc2.intervalIntegrable (μ := volume) _ _
      have hI := intervalIntegral.integral_mono_on (by linarith : -(p.L / 2) ≤ p.L / 2)
        hi_g0 (hi_c1.add hi_c2) fun x _ => hle_pt x
      rw [intervalIntegral.integral_add hi_c1 hi_c2] at hI
      exact (div_le_div_of_nonneg_right hI hL.le).trans (by rw [add_div]; exact add_le_add hu''_L2 hv''_L2)
    have hI_f : (∫ x in -(p.L / 2)..(p.L / 2), (fN'' x) ^ 2) / p.L ≤
        2 * A ^ 2 + 2 * M₁ ^ 2 * ((normS p 2 u) ^ 2 + (normS p 2 v) ^ 2) := by
      have hi1 : IntervalIntegrable (fun x => (fN'' x) ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
        (hc_f2.pow 2).intervalIntegrable _ _
      have hi_g : IntervalIntegrable (fun x => ‖γ'' x‖ ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
        (hc_γ''.norm.pow 2).intervalIntegrable (μ := volume) _ _
      have hi2 : IntervalIntegrable (fun x => 2 * A ^ 2 + 2 * M₁ ^ 2 * ‖γ'' x‖ ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
        intervalIntegrable_const.add (hi_g.const_mul (2 * M₁ ^ 2))
      have h := intervalIntegral.integral_mono_on (by linarith) hi1 hi2 fun x _ => hpt x
      rw [intervalIntegral.integral_add intervalIntegrable_const (hi_g.const_mul (2 * M₁ ^ 2)),
        intervalIntegral.integral_const, smul_eq_mul, show p.L / 2 - -(p.L / 2) = p.L by ring,
        intervalIntegral.integral_const_mul] at h
      have hdiv := div_le_div_of_nonneg_right h hL.le
      rw [add_div, mul_div_cancel_left₀ _ hL.ne', mul_div_assoc] at hdiv
      have hmul : 2 * M₁ ^ 2 * ((∫ x in -(p.L / 2)..(p.L / 2), ‖γ'' x‖ ^ 2) / p.L) ≤
          2 * M₁ ^ 2 * ((normS p 2 u) ^ 2 + (normS p 2 v) ^ 2) :=
        mul_le_mul_of_nonneg_left hγ''_int (by positivity)
      exact hdiv.trans (add_le_add le_rfl hmul)
    exact hI_f.trans (quad_H2_combine (norm_nonneg (fderiv ℝ p.g z₁))
      (norm_nonneg (fderiv ℝ (fderiv ℝ p.g) z₂)) hC_s_pos.le (by dsimp only [C_d]; linarith))
  -- Combine `q_j * G_j^2 ≤ (1 + μ_j)^2 * a_fn_j^2 ≤ 3 * (a_fn_j^2 + (μ_j * a_fn_j)^2)` (and `j = 0`):
  refine normS2_of_fin_bound (by positivity) fun M => ?_
  have hsq_M : ‖normS2FinCLM p M (G p n e u v)‖ ^ 2 ≤
      (C_G2 * (1 + (normS p 2 u) ^ 2 + (normS p 2 v) ^ 2)) ^ 2 := by
    rw [normS2FinCLM_sq_eq]
    have hterm : ∀ j : ℕ, q p j * (G p n e u v j) ^ 2 ≤
        (if j = 0 then (1 : ℝ) else 0) + 3 * (a_fn j) ^ 2 + 3 * (μ p j * a_fn j) ^ 2 := by
      intro j
      by_cases hj : j = 0
      · subst hj; simp [G, q_zero, flat_apply, Q_apply, proj_apply, mu_zero]; positivity
      · simp only [hj, ↓reduceIte, zero_add, G, proj_apply, lp.coeFn_add, Pi.add_apply, flat_apply, Q_apply]
        have hsm : Memℓp (pointwise p p.g e u v) 2 :=
          (ip.hsafe_ball e ⟨he.1, he.2.trans (min_le_left _ _)⟩ u v
            (lt_of_lt_of_le hu (min_le_left _ _)) (lt_of_lt_of_le hv (min_le_left _ _))).2.2
        split_ifs
        · rw [bundle_apply_of_mem hsm j]
          have hpw : pointwise p p.g e u v j = Real.sqrt (q p j) * a_fn j := by
            dsimp only [pointwise, analysis, a_fn]; exact mul_div_assoc _ _ _
          rw [hpw, mul_pow, Real.sq_sqrt (q_pos p j).le]
          change (1 + μ p j) * ((1 + μ p j) * (a_fn j) ^ 2) ≤ _
          have hμ_nn : 0 ≤ μ p j := mu_nonneg p j
          have ha_nn : 0 ≤ (a_fn j) ^ 2 := sq_nonneg _
          have hq3 : (1 + μ p j) ^ 2 ≤ 3 + 3 * μ p j ^ 2 := by nlinarith [sq_nonneg (1 - μ p j)]
          calc (1 + μ p j) * ((1 + μ p j) * (a_fn j) ^ 2)
              = (1 + μ p j) ^ 2 * (a_fn j) ^ 2 := by ring
            _ ≤ (3 + 3 * μ p j ^ 2) * (a_fn j) ^ 2 := mul_le_mul_of_nonneg_right hq3 ha_nn
            _ = 3 * (a_fn j) ^ 2 + 3 * (μ p j * a_fn j) ^ 2 := by ring
        · simp; positivity
    have hsum_le : ∑ j ∈ Finset.range M, q p j * (G p n e u v j) ^ 2 ≤
        1 + 3 * (∑ j ∈ Finset.range M, (a_fn j) ^ 2) +
        3 * (∑ j ∈ Finset.range M, (μ p j * a_fn j) ^ 2) := by
      calc _ ≤ ∑ j ∈ Finset.range M, ((if j = 0 then (1 : ℝ) else 0) +
              3 * (a_fn j) ^ 2 + 3 * (μ p j * a_fn j) ^ 2) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (∑ j ∈ Finset.range M, if j = 0 then (1 : ℝ) else 0) +
            3 * (∑ j ∈ Finset.range M, (a_fn j) ^ 2) +
            3 * (∑ j ∈ Finset.range M, (μ p j * a_fn j) ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ _ := by
            have h0 : ∑ j ∈ Finset.range M, (if j = 0 then (1 : ℝ) else 0) ≤ 1 := by
              by_cases hM0 : 0 < M
              · rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_range.mpr hM0) h)]; simp
              · simp [Nat.eq_zero_of_not_pos hM0]
            linarith
    have hL := hL2_sum M
    have hH := hH2_sum M
    have hY_ge : 1 ≤ 1 + (normS p 2 u) ^ 2 + (normS p 2 v) ^ 2 := by
      linarith [sq_nonneg (normS p 2 u), sq_nonneg (normS p 2 v)]
    have hC_sq : 3 * (1 + M₀ ^ 2 + C_d ^ 2) ≤ C_G2 ^ 2 := by
      have hM0 : 0 ≤ M₀ := abs_nonneg _
      have hCd : 0 ≤ C_d := by
        have := norm_nonneg (fderiv ℝ (fderiv ℝ p.g) z₂)
        have := norm_nonneg (fderiv ℝ p.g z₁)
        dsimp only [C_d]; positivity
      have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3n : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      have hsq_exp : (1 + M₀ ^ 2 + C_d ^ 2) ≤ (1 + M₀ + C_d) ^ 2 := by
        nlinarith [mul_nonneg hM0 hCd]
      have h1 : 3 * (1 + M₀ ^ 2 + C_d ^ 2) ≤ (Real.sqrt 3 * (1 + M₀ + C_d)) ^ 2 := by
        rw [mul_pow, hs3]; linarith
      dsimp only [C_G2]
      have h2 : Real.sqrt 3 * (1 + M₀ + C_d) ≤ Real.sqrt 3 * (1 + M₀ + C_d) + 1 := by linarith
      exact h1.trans (pow_le_pow_left₀ (by positivity) h2 2)
    have hY_sq : 1 ≤ (1 + (normS p 2 u) ^ 2 + (normS p 2 v) ^ 2) ^ 2 := by
      have : (1 : ℝ) ^ 2 ≤ (1 + (normS p 2 u) ^ 2 + (normS p 2 v) ^ 2) ^ 2 :=
        pow_le_pow_left₀ zero_le_one hY_ge 2
      simpa using this
    calc ∑ j ∈ Finset.range M, q p j * (G p n e u v j) ^ 2
        ≤ 1 + 3 * M₀ ^ 2 + 3 * (C_d * (1 + (normS p 2 u) ^ 2 + (normS p 2 v) ^ 2)) ^ 2 := by linarith
      _ ≤ 3 * (1 + M₀ ^ 2 + C_d ^ 2) * (1 + (normS p 2 u) ^ 2 + (normS p 2 v) ^ 2) ^ 2 := by
          have ht1 : (1 : ℝ) ≤ 3 * (1 + (normS p 2 u) ^ 2 + (normS p 2 v) ^ 2) ^ 2 := by linarith [hY_sq]
          have ht2 : 3 * M₀ ^ 2 ≤ 3 * M₀ ^ 2 * (1 + (normS p 2 u) ^ 2 + (normS p 2 v) ^ 2) ^ 2 :=
            le_mul_of_one_le_right (mul_nonneg (by norm_num) (sq_nonneg M₀)) hY_sq
          have ht3 : 3 * (C_d * (1 + (normS p 2 u) ^ 2 + (normS p 2 v) ^ 2)) ^ 2 =
              3 * C_d ^ 2 * (1 + (normS p 2 u) ^ 2 + (normS p 2 v) ^ 2) ^ 2 := by ring
          linarith
      _ ≤ (C_G2 * (1 + (normS p 2 u) ^ 2 + (normS p 2 v) ^ 2)) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right hC_sq (sq_nonneg _)
  exact le_of_sq_le_sq hsq_M (by positivity)

/-! ### 3. Uniform `X`-norm bound on `V_slow t` -/

private lemma norm_lapHeat_le_normS2 {p : Model} {d τ : ℝ} (hdt : 0 < d * τ) {z : X}
    (hs : Summable fun j : ℕ => q p j * (z j) ^ 2) :
    ‖lapHeat p d τ z‖ ≤ (d * τ) ^ (-(1 / 2 : ℝ)) * normS p 2 z := by
  have hsq : ‖lapHeat p d τ z‖ ^ 2 ≤ ((d * τ) ^ (-(1 / 2 : ℝ)) * normS p 2 z) ^ 2 := by
    rw [norm_sq_eq_tsum, mul_pow, show ((d * τ) ^ (-(1 / 2 : ℝ))) ^ 2 = (d * τ)⁻¹ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hdt.le]
      rw [show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one],
      normS2_sq_eq, ← tsum_mul_left]
    refine (summable_sq (lapHeat p d τ z)).tsum_le_tsum (fun j => ?_) (hs.mul_left _)
    rw [lapHeat_apply hdt, mul_pow, mul_pow, neg_sq,
      show (Real.exp (-d * μ p j * τ)) ^ 2 = Real.exp (-2 * (d * τ * μ p j)) by
        rw [← Real.exp_nat_mul]; congr 1; ring]
    have hμ_nn : 0 ≤ μ p j := mu_nonneg p j
    have hx_nn : 0 ≤ d * τ * μ p j := mul_nonneg hdt.le hμ_nn
    have hexp_bd : (d * τ * μ p j) * Real.exp (-2 * (d * τ * μ p j)) ≤ 1 := by
      calc (d * τ * μ p j) * Real.exp (-2 * (d * τ * μ p j))
          ≤ (d * τ * μ p j) * Real.exp (-(d * τ * μ p j)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx_nn
        _ ≤ 1 := by
            have := Real.add_one_le_exp (d * τ * μ p j)
            have : (d * τ * μ p j) * Real.exp (-(d * τ * μ p j)) ≤
                Real.exp (d * τ * μ p j) * Real.exp (-(d * τ * μ p j)) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
            rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have hmu_bd : μ p j ^ 2 * Real.exp (-2 * (d * τ * μ p j)) ≤ (d * τ)⁻¹ * q p j := by
      have h1 : μ p j * Real.exp (-2 * (d * τ * μ p j)) ≤ (d * τ)⁻¹ := by
        have h' : (d * τ)⁻¹ * ((d * τ * μ p j) * Real.exp (-2 * (d * τ * μ p j))) ≤ (d * τ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp_bd (inv_nonneg.mpr hdt.le)
        rw [mul_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hdt.ne', one_mul] at h'
        exact h'
      calc μ p j ^ 2 * Real.exp (-2 * (d * τ * μ p j))
          = (μ p j * Real.exp (-2 * (d * τ * μ p j))) * μ p j := by ring
        _ ≤ (d * τ)⁻¹ * q p j :=
            mul_le_mul h1 (show μ p j ≤ 1 + μ p j by linarith) hμ_nn (inv_nonneg.mpr hdt.le)
    exact (mul_le_mul_of_nonneg_right hmu_bd (sq_nonneg (z j))).trans_eq (by ring)
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.rpow_nonneg hdt.le _) (Real.sqrt_nonneg _))

private lemma lapHeat_int_S2_bound {p : Model} {e t B : ℝ} {g : ℝ → X}
    (he : 0 < e) (ht : 0 < t) (_hB : 0 ≤ B)
    (hg_c : ContinuousOn (fun r => e • g r) (Icc (t / 2) t))
    (hg_s2 : ∀ r ∈ Icc (t / 2) t, Summable (fun j => q p j * (g r j) ^ 2) ∧ normS p 2 (g r) ≤ B) :
    IntervalIntegrable (fun r => lapHeat p e (t - r) (e • g r)) volume (t / 2) t ∧
    ‖∫ r in (t / 2)..t, lapHeat p e (t - r) (e • g r)‖ ≤ 2 * Real.sqrt (e * (t / 2)) * B := by
  have hpt : ∀ r ∈ Ioo (t / 2) t,
      ‖lapHeat p e (t - r) (e • g r)‖ ≤ Real.sqrt e * B * (t - r) ^ ((1 / 2 : ℝ) - 1) := fun r hr => by
    have htr : 0 < t - r := sub_pos.mpr hr.2
    have h1 := norm_lapHeat_le_normS2 (mul_pos he htr) (hg_s2 r ⟨hr.1.le, hr.2.le⟩).1
    have hpow_e : e * e ^ (-(1 / 2 : ℝ)) = Real.sqrt e := by
      calc e * e ^ (-(1 / 2 : ℝ)) = e ^ (1 : ℝ) * e ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = e ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add he _ _).symm
        _ = Real.sqrt e := by norm_num; exact (Real.sqrt_eq_rpow e).symm
    calc ‖lapHeat p e (t - r) (e • g r)‖
        = e * ‖lapHeat p e (t - r) (g r)‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos he]
      _ ≤ e * ((e * (t - r)) ^ (-(1 / 2 : ℝ)) * B) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (hg_s2 r ⟨hr.1.le, hr.2.le⟩).2
            (Real.rpow_nonneg (mul_pos he htr).le _))) he.le
      _ = Real.sqrt e * B * (t - r) ^ ((1 / 2 : ℝ) - 1) := by
          rw [Real.mul_rpow he.le htr.le, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
          calc _ = (e * e ^ (-(1 / 2 : ℝ))) * B * (t - r) ^ (-(1 / 2 : ℝ)) := by ring
            _ = _ := by rw [hpow_e]
  have hdom : IntegrableOn (fun r : ℝ => Real.sqrt e * B * (t - r) ^ ((1 / 2 : ℝ) - 1)) (Ioc (t / 2) t) volume :=
    (integrableOn_sub_rpow_neg' (half_lt_self ht) (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.sqrt e * B)
  have hmeas_oo : AEStronglyMeasurable (fun r => lapHeat p e (t - r) (e • g r))
      (volume.restrict (Ioo (t / 2) t)) :=
    (continuousOn_lapHeat_apply_pair he (continuousOn_const.sub continuousOn_id)
      (fun _ (hr : _ ∈ Ioo (t / 2) t) => sub_pos.mpr hr.2)
      (hg_c.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
  have hmeas : AEStronglyMeasurable (fun r => lapHeat p e (t - r) (e • g r))
      (volume.restrict (Ioc (t / 2) t)) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hio : IntegrableOn (fun r => lapHeat p e (t - r) (e • g r)) (Ioc (t / 2) t) volume := by
    refine hdom.mono' hmeas ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono hpt
  have hii : IntervalIntegrable (fun r => lapHeat p e (t - r) (e • g r)) volume (t / 2) t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (half_lt_self ht).le).mpr hio
  refine ⟨hii, ?_⟩
  have hI : ∫ r in (t / 2)..t, Real.sqrt e * B * (t - r) ^ ((1 / 2 : ℝ) - 1) =
      2 * Real.sqrt (e * (t / 2)) * B := by
    rw [intervalIntegral.integral_const_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) t (a := t / 2) (b := t)
    rw [sub_self, show t - t / 2 = t / 2 by ring] at hsub
    rw [hsub, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
      show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, Real.zero_rpow (by norm_num), sub_zero,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul he.le]; ring
  have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
    (f := fun r => lapHeat p e (t - r) (e • g r)) (μ := volume) (half_lt_self ht).le
  refine hnorm_le.trans ?_
  rw [← hI, intervalIntegral.integral_of_le (half_lt_self ht).le,
    intervalIntegral.integral_of_le (half_lt_self ht).le,
    ← integral_Ioo_eq_Ioc', ← integral_Ioo_eq_Ioc']
  exact setIntegral_mono_on (IntegrableOn.mono_set hio.norm Ioo_subset_Ioc_self)
    (IntegrableOn.mono_set hdom Ioo_subset_Ioc_self) measurableSet_Ioo hpt

private lemma V_slow_eq_duhamel {p : Model} {n : ℕ} {e t : ℝ} {v g : ℝ → X} {V_slow : X}
    (he : 0 < e) (ht : 0 < t)
    (hm_sub : mild p n e (t / 2) (Icc (t / 2) t) (v (t / 2)) (fun r => e • g r) v)
    (hlap : lap p (v t) (V_slow - g t))
    (hlap_ii : IntervalIntegrable (fun r => lapHeat p e (t - r) (e • g r)) volume (t / 2) t) :
    V_slow = lapHeat p e (t - t / 2) (v (t / 2)) +
      (∫ r in (t / 2)..t, lapHeat p e (t - r) (e • g r)) + g t := by
  obtain ⟨_, hi_m, heq_m⟩ := hm_sub.2.2 t ⟨(half_lt_self ht).le, le_rfl⟩
  ext j
  by_cases hj : j = 0
  · subst hj
    have h0 : V_slow 0 - g t 0 = 0 := by simpa [mu_zero] using hlap 0
    simp only [lp.coeFn_add, Pi.add_apply, lapHeat_zero_coord, zero_add]
    have hiz : (∫ r in (t / 2)..t, lapHeat p e (t - r) (e • g r)) 0 = 0 := by
      have hcomm : (∫ r in (t / 2)..t, lapHeat p e (t - r) (e • g r)) 0 =
          ∫ r in (t / 2)..t, coordCLM 0 (lapHeat p e (t - r) (e • g r)) :=
        ((coordCLM 0).intervalIntegral_comp_comm hlap_ii).symm
      rw [hcomm, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r _ => ?_,
        intervalIntegral.integral_zero]
      change (lapHeat p e (t - r) (e • g r)) 0 = 0
      exact lapHeat_zero_coord _ _ _
    rw [hiz, zero_add]; linarith
  · have hlp := hlap j
    rw [lp.coeFn_sub, Pi.sub_apply] at hlp
    have hvj := congrArg (coordCLM j) heq_m
    change v t j = (heat p (e * (t - t / 2)) (v (t / 2))) j +
      coordCLM j (∫ r in (t / 2)..t, heat p (e * (t - r)) (e • g r)) at hvj
    rw [hvj, ← (coordCLM j).intervalIntegral_comp_comm hi_m] at hlp
    have hI_eq : -μ p j * ∫ r in (t / 2)..t, coordCLM j (heat p (e * (t - r)) (e • g r)) =
        ∫ r in (t / 2)..t, coordCLM j (lapHeat p e (t - r) (e • g r)) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (half_lt_self ht).le,
        intervalIntegral.integral_of_le (half_lt_self ht).le,
        ← integral_Ioo_eq_Ioc', ← integral_Ioo_eq_Ioc']
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      change -μ p j * (heat p (e * (t - r)) (e • g r)) j = (lapHeat p e (t - r) (e • g r)) j
      have ht1 : 0 < e * (t - r) := mul_pos he (sub_pos.mpr hr.2)
      rw [heat_apply p (e * (t - r)) ht1.le, lapHeat_apply ht1,
          show -μ p j * (e * (t - r)) = -e * μ p j * (t - r) by ring]; ring
    have hterm0 : -μ p j * (heat p (e * (t - t / 2)) (v (t / 2))) j =
        (lapHeat p e (t - t / 2) (v (t / 2))) j := by
      have ht0 : 0 < e * (t - t / 2) := mul_pos he (by linarith)
      rw [heat_apply p (e * (t - t / 2)) ht0.le, lapHeat_apply ht0,
          show -μ p j * (e * (t - t / 2)) = -e * μ p j * (t - t / 2) by ring]; ring
    rw [mul_add, hterm0, hI_eq] at hlp
    change V_slow j = (lapHeat p e (t - t / 2) (v (t / 2))) j +
      coordCLM j (∫ r in (t / 2)..t, lapHeat p e (t - r) (e • g r)) + g t j
    rw [← (coordCLM j).intervalIntegral_comp_comm hlap_ii]
    linarith

private lemma coupled_FG_bounds_cont {p : Model} (ip : IncomingParams p) (n : ℕ) {e T : ℝ}
    {u v : ℝ → X} (he : e ∈ Icc 0 ip.e_safe)
    (huc : ContinuousOn u (Icc 0 T)) (hvc : ContinuousOn v (Icc 0 T))
    (hbd : ∀ r ∈ Icc 0 T, ‖u r‖ < ip.R_inc ∧ ‖v r‖ < ip.R_inc) :
    (∀ r ∈ Icc 0 T, ‖F p n e (u r) (v r)‖ ≤ ‖F p 0 0 0 0‖ + ip.L_F_e * ip.R_inc + ip.C_Fe * ip.e_safe) ∧
    (∀ r ∈ Icc 0 T, ‖G p n e (u r) (v r)‖ ≤ ‖G p 0 0 0 0‖ + ip.L_G_e * ip.R_inc + ip.C_Ge * ip.e_safe) ∧
    ContinuousOn (fun r => F p n e (u r) (v r)) (Icc 0 T) ∧
    ContinuousOn (fun r => e • G p n e (u r) (v r)) (Icc 0 T) := by
  have h0n : ‖(0 : X)‖ < ip.R_inc := by simpa using ip.hR_inc_pos
  have hLF_pos : 0 < ip.L_F_e := lt_of_lt_of_le one_pos ip.hL_F_e_ge
  have hLG_pos : 0 < ip.L_G_e := lt_of_lt_of_le one_pos ip.hL_G_e_ge
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_,
    (continuous_const_smul e).comp_continuousOn fun r hr => ?_⟩
  · have hu_i := (hbd r hr).1; have hv_i := (hbd r hr).2
    have h1 := ip.hF_lip n e he (u r) (v r) 0 0 hu_i hv_i h0n h0n
    have h2 := ip.hF_e_lip n e he 0 0 h0n h0n
    have h3 : ‖F p n 0 0 0‖ ≤ ‖F p 0 0 0 0‖ := by
      have heq : F p n 0 0 0 = proj n (F p 0 0 0 0) := by
        ext j; simp only [F, proj_apply]; by_cases h : n = 0 ∨ j < n <;> simp [h]
      rw [heq]; exact norm_proj_le n _
    have htri : ‖F p n e (u r) (v r)‖ ≤ ‖F p n 0 0 0‖ + ‖F p n e 0 0 - F p n 0 0 0‖ +
        ‖F p n e (u r) (v r) - F p n e 0 0‖ := by
      have := norm_add_le (F p n 0 0 0 + (F p n e 0 0 - F p n 0 0 0)) (F p n e (u r) (v r) - F p n e 0 0)
      have h' := norm_add_le (F p n 0 0 0) (F p n e 0 0 - F p n 0 0 0)
      rw [show F p n 0 0 0 + (F p n e 0 0 - F p n 0 0 0) + (F p n e (u r) (v r) - F p n e 0 0) =
        F p n e (u r) (v r) by abel] at this
      linarith
    simp only [sub_zero] at h1
    have hL1 := mul_le_mul_of_nonneg_left (max_le hu_i.le hv_i.le) hLF_pos.le
    have hL2 := mul_le_mul_of_nonneg_left he.2 ip.hC_Fe_pos.le
    linarith
  · have hu_i := (hbd r hr).1; have hv_i := (hbd r hr).2
    have h1 := ip.hG_lip n e he (u r) (v r) 0 0 hu_i hv_i h0n h0n
    have h2 := ip.hG_e_lip n e he 0 0 h0n h0n
    have h3 : ‖G p n 0 0 0‖ ≤ ‖G p 0 0 0 0‖ := by
      have heq : G p n 0 0 0 = proj n (G p 0 0 0 0) := by
        ext j; simp only [G, proj_apply, lp.coeFn_add, Pi.add_apply, flat_apply, Q_apply]
        by_cases h : n = 0 ∨ j < n
        · simp [h]
        · have hj0 : j ≠ 0 := by rintro rfl; exact h (Or.inr (Nat.pos_of_ne_zero fun hn => h (Or.inl hn)))
          simp [h, hj0]
      rw [heq]; exact norm_proj_le n _
    have htri : ‖G p n e (u r) (v r)‖ ≤ ‖G p n 0 0 0‖ + ‖G p n e 0 0 - G p n 0 0 0‖ +
        ‖G p n e (u r) (v r) - G p n e 0 0‖ := by
      have := norm_add_le (G p n 0 0 0 + (G p n e 0 0 - G p n 0 0 0)) (G p n e (u r) (v r) - G p n e 0 0)
      have h' := norm_add_le (G p n 0 0 0) (G p n e 0 0 - G p n 0 0 0)
      rw [show G p n 0 0 0 + (G p n e 0 0 - G p n 0 0 0) + (G p n e (u r) (v r) - G p n e 0 0) =
        G p n e (u r) (v r) by abel] at this
      linarith
    simp only [sub_zero] at h1
    have hL1 := mul_le_mul_of_nonneg_left (max_le hu_i.le hv_i.le) hLG_pos.le
    have hL2 := mul_le_mul_of_nonneg_left he.2 ip.hC_Ge_pos.le
    linarith
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (huc r hr) (ε / ip.L_F_e) (div_pos hε hLF_pos)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hvc r hr) (ε / ip.L_F_e) (div_pos hε hLF_pos)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hd => ?_⟩
    rw [dist_eq_norm]
    refine (ip.hF_lip n e he _ _ _ _ (hbd s hs).1 (hbd s hs).2 (hbd r hr).1 (hbd r hr).2).trans_lt ?_
    have hd1 := hb₁ hs (lt_of_lt_of_le hd (min_le_left _ _))
    have hd2 := hb₂ hs (lt_of_lt_of_le hd (min_le_right _ _))
    rw [dist_eq_norm] at hd1 hd2
    exact (mul_lt_mul_of_pos_left (max_lt hd1 hd2) hLF_pos).trans_eq (mul_div_cancel₀ _ hLF_pos.ne')
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (huc r hr) (ε / ip.L_G_e) (div_pos hε hLG_pos)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hvc r hr) (ε / ip.L_G_e) (div_pos hε hLG_pos)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hd => ?_⟩
    rw [dist_eq_norm]
    refine (ip.hG_lip n e he _ _ _ _ (hbd s hs).1 (hbd s hs).2 (hbd r hr).1 (hbd r hr).2).trans_lt ?_
    have hd1 := hb₁ hs (lt_of_lt_of_le hd (min_le_left _ _))
    have hd2 := hb₂ hs (lt_of_lt_of_le hd (min_le_right _ _))
    rw [dist_eq_norm] at hd1 hd2
    exact (mul_lt_mul_of_pos_left (max_lt hd1 hd2) hLG_pos).trans_eq (mul_div_cancel₀ _ hLG_pos.ne')

private lemma finish_V_bound {a b c A B C x : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha : a ≤ A * x) (hb : b ≤ B * (1 + x)) (hc : c ≤ C) :
    a + b + c ≤ (A + B + C + 1) * (1 + x) := by
  have h1 : A * x ≤ A * (1 + x) := mul_le_mul_of_nonneg_left (by linarith) hA
  have h2 : C ≤ C * (1 + x) := le_mul_of_one_le_right hC (by linarith)
  linarith

/-- Uniform `X`-norm bound on `V_slow t` for any coupled mild solution with `2 ≤ t` and
`e * t ≤ 2 * ip.rp.b_max`. Independent of rank `n : ℕ`, `e`, `t`, and `T`. -/
theorem norm_V_slow_of_coupled {p : Model} (ip : IncomingParams p) (ha : admissible p) :
    ∃ r_G2 > (0 : ℝ), r_G2 ≤ ip.R_inc ∧ ∃ e_G2 > (0 : ℝ), e_G2 ≤ ip.e_safe ∧
    ∃ C_V > (0 : ℝ), ∀ (n : ℕ) {e T t : ℝ} {u₀ v₀ : X} {u v : ℝ → X} {V_slow : X},
      e ∈ Ioo 0 e_G2 → t ∈ Ioc 0 T → 2 ≤ t → e * t ≤ 2 * ip.rp.b_max →
      mild p n 1 0 (Icc 0 T) u₀ (fun r => F p n e (u r) (v r)) u →
      mild p n e 0 (Icc 0 T) v₀ (fun r => e • G p n e (u r) (v r)) v →
      (∀ r ∈ Icc 0 T, ‖u r‖ < r_G2 ∧ ‖v r‖ < r_G2) →
      proj n V_slow = V_slow →
      lap p (v t) (V_slow - G p n e (u t) (v t)) →
      ‖V_slow‖ ≤ C_V * (1 + (e * t)⁻¹) := by
  obtain ⟨C₂, hC₂, hsmoo⟩ := mild_normS2_bound
  obtain ⟨r_G2, hr_G2, hr_G2_le, e_G2, he_G2, he_G2_le, C_G2, hC_G2, hG2⟩ := G_normS2_bound ip ha
  set M_F := ‖F p 0 0 0 0‖ + ip.L_F_e * ip.R_inc + ip.C_Fe * ip.e_safe
  set M_G := ‖G p 0 0 0 0‖ + ip.L_G_e * ip.R_inc + ip.C_Ge * ip.e_safe
  have hM_F_nn : 0 ≤ M_F := by have := ip.hL_F_e_ge; have := ip.hR_inc_pos; have := ip.hC_Fe_pos; have := ip.he_safe_pos; positivity
  have hM_G_nn : 0 ≤ M_G := by have := ip.hL_G_e_ge; have := ip.hR_inc_pos; have := ip.hC_Ge_pos; have := ip.he_safe_pos; positivity
  set C_u2 := C₂ * (2 * ip.R_inc + 3 * M_F)
  set C_v2 := C₂ * (2 * ip.R_inc + (2 * ip.rp.b_max + 2 * Real.sqrt (2 * ip.rp.b_max)) * M_G)
  set C_v2_s := Real.sqrt 2 * C₂ * ip.R_inc
  set K_G := C_G2 * (1 + C_u2 ^ 2 + 2 * C_v2 ^ 2 + 2 * C_v2_s ^ 2)
  set C_V := 2 * ip.R_inc + 2 * Real.sqrt (2 * ip.rp.b_max) * K_G + M_G + 1
  have hC_V_pos : 0 < C_V := by
    have := ip.hR_inc_pos; have := ip.rp.hb_max_pos; have := hC_G2; have := hC₂
    have hCu : 0 ≤ C_u2 := by dsimp only [C_u2]; positivity
    have hCv : 0 ≤ C_v2 := by dsimp only [C_v2]; positivity
    have hCvs : 0 ≤ C_v2_s := by dsimp only [C_v2_s]; positivity
    have hKG : 0 ≤ K_G := by dsimp only [K_G]; positivity
    dsimp only [C_V]; positivity
  refine ⟨r_G2, hr_G2, hr_G2_le, e_G2, he_G2, he_G2_le, C_V, hC_V_pos,
    fun n {e T t u₀ v₀ u v V_slow} he ht ht2 het hmu hmv hbd _hVp hlap => ?_⟩
  have he_safe : e ∈ Icc 0 ip.e_safe := ⟨he.1.le, he.2.le.trans he_G2_le⟩
  obtain ⟨hF_bd, hG_bd, hF_c, hG_c⟩ := coupled_FG_bounds_cont ip n he_safe hmu.2.1 hmv.2.1
    fun r hr => ⟨(hbd r hr).1.trans_le hr_G2_le, (hbd r hr).2.trans_le hr_G2_le⟩
  have hu_s2 : ∀ r ∈ Icc (t / 2) t, Summable (fun j => q p j * (u r j) ^ 2) ∧ normS p 2 (u r) ≤ C_u2 := by
    intro r hr
    have hr1 : 1 ≤ r := by linarith [ht2, hr.1]
    have hm_sub := mild_restrict_right zero_le_one (by linarith : (0 : ℝ) ≤ r - 1) (by linarith : r - 1 ≤ r)
      (mild_mono hmu (Icc_subset_Icc_right (hr.2.trans ht.2)))
    obtain ⟨hs, hb⟩ := hsmoo one_pos (by linarith : r - 1 < r) hM_F_nn hm_sub
      (hF_c.mono (Icc_subset_Icc (by linarith) (hr.2.trans ht.2)))
      (fun τ hτ => hF_bd τ ⟨by linarith [hτ.1], hτ.2.trans (hr.2.trans ht.2)⟩)
      r ⟨by linarith, le_rfl⟩
    refine ⟨hs, hb.trans ?_⟩
    rw [show r - (r - 1) = 1 by ring, one_mul, Real.one_rpow, Real.sqrt_one, div_one]
    have hu0 : ‖u (r - 1)‖ ≤ ip.R_inc := ((hbd (r - 1) ⟨by linarith, by linarith [hr.2, ht.2]⟩).1.trans_le hr_G2_le).le
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    have h12 : (1 : ℝ) + 2 * 1 = 3 := by norm_num
    rw [h11, h12]; dsimp only [C_u2]; exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hu0 (by norm_num)) le_rfl) hC₂.le
  have hv_s2 : ∀ r ∈ Icc (t / 2) t, Summable (fun j => q p j * (v r j) ^ 2) ∧
      normS p 2 (v r) ≤ C_v2 + C_v2_s * (e * t) ^ (-(1 / 2 : ℝ)) := by
    intro r hr
    have hrp : 0 < r := by linarith [ht2, hr.1]
    obtain ⟨hs, hb⟩ := hsmoo he.1 hrp (mul_nonneg he.1.le hM_G_nn)
      (mild_mono hmv (Icc_subset_Icc_right (hr.2.trans ht.2)))
      (hG_c.mono (Icc_subset_Icc_right (hr.2.trans ht.2)))
      (fun τ hτ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos he.1]
        exact mul_le_mul_of_nonneg_left (hG_bd τ ⟨hτ.1, hτ.2.trans (hr.2.trans ht.2)⟩) he.1.le)
      r ⟨hrp, le_rfl⟩
    refine ⟨hs, hb.trans ?_⟩
    rw [sub_zero]
    have hv0 : ‖v₀‖ ≤ ip.R_inc := by
      rw [← hmv.1]
      exact ((hbd 0 ⟨le_rfl, by linarith [ht.1, ht.2]⟩).2.trans_le hr_G2_le).le
    have her_lo : e * t / 2 ≤ e * r := by nlinarith [he.1, hr.1]
    have her_hi : e * r ≤ 2 * ip.rp.b_max := by nlinarith [he.1, hr.2, het]
    have het_pos : 0 < e * t := mul_pos he.1 ht.1
    have hpow : (e * r) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 * (e * t) ^ (-(1 / 2 : ℝ)) := by
      calc (e * r) ^ (-(1 / 2 : ℝ))
          ≤ (e * t / 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (half_pos het_pos) her_lo (by norm_num)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (e * t) ^ (-(1 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow het_pos.le (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              inv_inv]; ring
        _ = Real.sqrt 2 * (e * t) ^ (-(1 / 2 : ℝ)) := by rw [← Real.sqrt_eq_rpow]
    have hsqrt_t : 2 * Real.sqrt r / Real.sqrt e * e = 2 * Real.sqrt (e * r) := by
      rw [Real.sqrt_mul he.1.le]; field_simp [(Real.sqrt_pos.mpr he.1).ne']; rw [Real.sq_sqrt he.1.le]
    have hmid : (r + 2 * Real.sqrt r / Real.sqrt e) * (e * M_G) ≤
        (2 * ip.rp.b_max + 2 * Real.sqrt (2 * ip.rp.b_max)) * M_G := by
      have heq_m : (r + 2 * Real.sqrt r / Real.sqrt e) * (e * M_G) = (e * r + 2 * Real.sqrt (e * r)) * M_G := by
        calc _ = (e * r + 2 * Real.sqrt r / Real.sqrt e * e) * M_G := by ring
          _ = (e * r + 2 * Real.sqrt (e * r)) * M_G := by rw [hsqrt_t]
      rw [heq_m]
      exact mul_le_mul_of_nonneg_right (add_le_add her_hi
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt her_hi) (by norm_num))) hM_G_nn
    have hlin : C₂ * ((1 + (e * r) ^ (-(1 / 2 : ℝ))) * ‖v₀‖ + (r + 2 * Real.sqrt r / Real.sqrt e) * (e * M_G)) ≤
        C₂ * ((1 + Real.sqrt 2 * (e * t) ^ (-(1 / 2 : ℝ))) * ip.R_inc +
          (2 * ip.rp.b_max + 2 * Real.sqrt (2 * ip.rp.b_max)) * M_G) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul (add_le_add le_rfl hpow) hv0 (norm_nonneg _) (by positivity)) hmid) hC₂.le
    refine hlin.trans ?_; dsimp only [C_v2, C_v2_s]; nlinarith [hC₂, ip.hR_inc_pos]
  have hhet_pos : 0 < e * t := mul_pos he.1 ht.1
  set B_G2 := K_G * (1 + (e * t)⁻¹)
  have hG_s2 : ∀ r ∈ Icc (t / 2) t,
      Summable (fun j => q p j * (G p n e (u r) (v r) j) ^ 2) ∧ normS p 2 (G p n e (u r) (v r)) ≤ B_G2 := fun r hr => by
    obtain ⟨hsu, hbu⟩ := hu_s2 r hr
    obtain ⟨hsv, hbv⟩ := hv_s2 r hr
    obtain ⟨hsg, hbg⟩ := hG2 n e (u r) (v r) ⟨he.1.le, he.2.le⟩
      (hbd r ⟨by linarith [ht.1, hr.1], hr.2.trans ht.2⟩).1
      (hbd r ⟨by linarith [ht.1, hr.1], hr.2.trans ht.2⟩).2 hsu hsv
    refine ⟨hsg, hbg.trans ?_⟩
    have hsq_u : (normS p 2 (u r)) ^ 2 ≤ C_u2 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbu 2
    have hsq_v : (normS p 2 (v r)) ^ 2 ≤ 2 * C_v2 ^ 2 + 2 * C_v2_s ^ 2 * (e * t)⁻¹ := by
      have hpow_sq : ((e * t) ^ (-(1 / 2 : ℝ))) ^ 2 = (e * t)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hhet_pos.le]
        rw [show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      have h2' : (C_v2 + C_v2_s * (e * t) ^ (-(1 / 2 : ℝ))) ^ 2 ≤
          2 * C_v2 ^ 2 + 2 * C_v2_s ^ 2 * (e * t)⁻¹ := by
        calc _ ≤ 2 * C_v2 ^ 2 + 2 * (C_v2_s * (e * t) ^ (-(1 / 2 : ℝ))) ^ 2 :=
              by linarith [sq_nonneg (C_v2 - C_v2_s * (e * t) ^ (-(1 / 2 : ℝ)))]
          _ = 2 * C_v2 ^ 2 + 2 * C_v2_s ^ 2 * ((e * t) ^ (-(1 / 2 : ℝ))) ^ 2 := by ring
          _ = 2 * C_v2 ^ 2 + 2 * C_v2_s ^ 2 * (e * t)⁻¹ := by rw [hpow_sq]
      exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hbv 2).trans h2'
    have hinv_nn : 0 ≤ (e * t)⁻¹ := inv_nonneg.mpr (mul_pos he.1 ht.1).le
    have hsum : 1 + (normS p 2 (u r)) ^ 2 + (normS p 2 (v r)) ^ 2 ≤
        (1 + C_u2 ^ 2 + 2 * C_v2 ^ 2 + 2 * C_v2_s ^ 2) * (1 + (e * t)⁻¹) := by
      have hnn1 : 0 ≤ (1 + C_u2 ^ 2 + 2 * C_v2 ^ 2) * (e * t)⁻¹ :=
        mul_nonneg (by positivity) hinv_nn
      have hnn2 : 0 ≤ 2 * C_v2_s ^ 2 := by positivity
      linarith [hsq_u, hsq_v]
    exact (mul_le_mul_of_nonneg_left hsum hC_G2.le).trans_eq (by dsimp only [B_G2, K_G]; ring)
  have hm_sub := mild_restrict_right he.1.le (by linarith [ht.1] : (0 : ℝ) ≤ t / 2)
    (by linarith [ht.1] : t / 2 ≤ t) (mild_mono hmv (Icc_subset_Icc_right ht.2))
  have hKG_nn : 0 ≤ K_G := by have := hC_G2.le; dsimp only [K_G]; positivity
  have hBG_nn : 0 ≤ B_G2 := mul_nonneg hKG_nn (add_nonneg zero_le_one (inv_nonneg.mpr hhet_pos.le))
  obtain ⟨hlap_ii, h2_raw⟩ := lapHeat_int_S2_bound (g := fun r => G p n e (u r) (v r))
    he.1 ht.1 hBG_nn (hG_c.mono (Icc_subset_Icc (by linarith [ht.1]) ht.2)) hG_s2
  have hV_eq := V_slow_eq_duhamel (g := fun r => G p n e (u r) (v r)) he.1 ht.1 hm_sub hlap hlap_ii
  rw [hV_eq]
  have h1 : ‖lapHeat p e (t - t / 2) (v (t / 2))‖ ≤ 2 * ip.R_inc * (e * t)⁻¹ := by
    have hpos_half : 0 < e * (t / 2) := mul_pos he.1 (half_pos ht.1)
    have hpos_sub : 0 < e * (t - t / 2) := by rwa [show t - t / 2 = t / 2 by ring]
    calc ‖lapHeat p e (t - t / 2) (v (t / 2))‖
        ≤ (e * (t - t / 2))⁻¹ * ‖v (t / 2)‖ := norm_lapHeat_apply_le hpos_sub _
      _ ≤ (e * (t / 2))⁻¹ * ip.R_inc := by
          rw [show t - t / 2 = t / 2 by ring]
          exact mul_le_mul_of_nonneg_left ((hbd (t / 2) ⟨(half_pos ht.1).le, (half_lt_self ht.1).le.trans ht.2⟩).2.trans_le hr_G2_le).le (inv_nonneg.mpr hpos_half.le)
      _ = 2 * ip.R_inc * (e * t)⁻¹ := by field_simp [he.1.ne', ht.1.ne']
  have h2 : ‖∫ r in (t / 2)..t, lapHeat p e (t - r) (e • G p n e (u r) (v r))‖ ≤
      2 * Real.sqrt (2 * ip.rp.b_max) * K_G * (1 + (e * t)⁻¹) := by
    have hsr_le : Real.sqrt (e * (t / 2)) ≤ Real.sqrt (2 * ip.rp.b_max) :=
      Real.sqrt_le_sqrt (by linarith [hhet_pos, het])
    exact h2_raw.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsr_le (by norm_num)) hBG_nn).trans_eq (by dsimp only [B_G2]; ring))
  have h3 : ‖G p n e (u t) (v t)‖ ≤ M_G := hG_bd t ⟨ht.1.le, ht.2⟩
  have htri := (norm_add_le (lapHeat p e (t - t / 2) (v (t / 2)) +
      ∫ r in (t / 2)..t, lapHeat p e (t - r) (e • G p n e (u r) (v r)))
      (G p n e (u t) (v t))).trans (add_le_add (norm_add_le _ _) le_rfl)
  exact htri.trans (finish_V_bound (inv_nonneg.mpr hhet_pos.le)
    (mul_nonneg (by norm_num) ip.hR_inc_pos.le) hM_G_nn h1 h2 h3)

end FoldExit.Incoming
