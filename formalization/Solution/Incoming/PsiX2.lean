module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.BridgeCore
public import Solution.Spectral.Bridge
public import Solution.Geometry.Graph
public import Solution.Geometry.GraphInvariance
public import Solution.Geometry.Fold
import all Mathlib.Basic.Real.Basic

public section

/-! # Rank-Uniform `ψ ∈ X²` Regularity (Finite-Mode Truncation + 2 IBPs + Bessel)

Proves `prod_mem_X2_of_lap` and `psi_mem_X2` with an explicit rank-uniform upper bound.
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff NNReal

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

/-! ### 1. Elementary helpers (finite sums, Bessel, 2 IBPs) -/

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b :=
      (IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)).congr_ae
        (ae_of_all _ fun x => Finset.sum_apply x s f)
    have hadd := intervalIntegral.integral_add (f := f i) (g := fun x => ∑ j ∈ s, f j x) h1 h2
    rw [hadd, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma sinMode_endpoints (p : Model) (hL : 0 < p.L) (j : ℕ) :
    sinMode p j (-(p.L / 2)) = 0 ∧ sinMode p j (p.L / 2) = 0 := by
  constructor
  · unfold sinMode; split_ifs with hj
    · rfl
    · rw [show (j : ℝ) * Real.pi * (-(p.L / 2) + p.L / 2) / p.L = 0 by ring, Real.sin_zero, mul_zero]
  · unfold sinMode; split_ifs with hj
    · rfl
    · rw [show (j : ℝ) * Real.pi * (p.L / 2 + p.L / 2) / p.L = (j : ℝ) * Real.pi by
        field_simp [hL.ne']; ring, Real.sin_nat_mul_pi, mul_zero]

private lemma mode_abs_le (p : Model) (j : ℕ) (x : ℝ) : |mode p j x| ≤ Real.sqrt 2 := by
  unfold mode; split_ifs
  · rw [abs_one]; exact Real.one_le_sqrt.mpr (by norm_num)
  · rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)

private lemma sinMode_abs_le (p : Model) (j : ℕ) (x : ℝ) : |sinMode p j x| ≤ Real.sqrt 2 := by
  unfold sinMode; split_ifs
  · rw [abs_zero]; exact Real.sqrt_nonneg _
  · rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

private lemma integral_mode_sq_eq {p : Model} (hL : 0 < p.L) (j : ℕ) :
    ∫ x in -(p.L / 2)..(p.L / 2), mode p j x * mode p j x = p.L := by
  have ho := integral_mode_mul_mode hL j j; rw [ite_eq_left rfl] at ho
  have := congrArg (· * p.L) ho; simpa [div_mul_cancel₀ _ hL.ne'] using this

private lemma integral_mode_orth_eq {p : Model} (hL : 0 < p.L) {j k : ℕ} (hjk : j ≠ k) :
    ∫ x in -(p.L / 2)..(p.L / 2), mode p j x * mode p k x = 0 := by
  have ho := integral_mode_mul_mode hL j k; rw [ite_eq_right hjk] at ho
  have := congrArg (· * p.L) ho; simpa [div_mul_cancel₀ _ hL.ne'] using this

private lemma bessel_mode_le {p : Model} (hL : 0 < p.L) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-(p.L / 2)) (p.L / 2))) (M : ℕ) :
    ∑ j ∈ Finset.range M, ((∫ x in -(p.L / 2)..(p.L / 2), F x * mode p j x) / p.L) ^ 2 ≤
      (∫ x in -(p.L / 2)..(p.L / 2), (F x) ^ 2) / p.L := by
  let c : ℕ → ℝ := fun j => (∫ x in -(p.L / 2)..(p.L / 2), F x * mode p j x) / p.L
  let S : ℝ → ℝ := fun x => ∑ j ∈ Finset.range M, c j * mode p j x
  have hS_cont : Continuous S := continuous_finset_sum' _ fun j _ =>
    continuous_const.mul (continuous_mode p j)
  have hnn : 0 ≤ ∫ x in -(p.L / 2)..(p.L / 2), (F x - S x) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hFS : (∫ x in -(p.L / 2)..(p.L / 2), F x * S x) = p.L * ∑ j ∈ Finset.range M, (c j) ^ 2 := by
    have hrew : (fun x => F x * S x) = fun x => ∑ j ∈ Finset.range M, c j * (F x * mode p j x) :=
      funext fun x => by dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, intervalIntegral_finset_sum' (f := fun j x => c j * (F x * mode p j x)) _ fun j _ =>
      (continuousOn_const.mul (hF.mul (continuous_mode p j).continuousOn)).intervalIntegrable_of_Icc (by linarith)]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]; dsimp only [c]; field_simp [hL.ne']
  have hSS : (∫ x in -(p.L / 2)..(p.L / 2), (S x) ^ 2) = p.L * ∑ j ∈ Finset.range M, (c j) ^ 2 := by
    have hrew : (fun x => (S x) ^ 2) = fun x =>
        ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M, (c j * c k) * (mode p j x * mode p k x) :=
      funext fun x => by
        dsimp only [S]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, intervalIntegral_finset_sum'
      (f := fun j x => ∑ k ∈ Finset.range M, (c j * c k) * (mode p j x * mode p k x)) _ fun j _ =>
      (continuous_finset_sum' _ fun k _ => continuous_const.mul
        ((continuous_mode p j).mul (continuous_mode p k))).intervalIntegrable _ _]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
    rw [intervalIntegral_finset_sum'
      (f := fun k x => (c j * c k) * (mode p j x * mode p k x)) _ fun k _ =>
      (continuous_const.mul ((continuous_mode p j).mul (continuous_mode p k))).intervalIntegrable _ _]
    rw [Finset.sum_eq_single j]
    · rw [intervalIntegral.integral_const_mul, integral_mode_sq_eq hL j]; ring
    · intro k _ hk; rw [intervalIntegral.integral_const_mul, integral_mode_orth_eq hL hk.symm, mul_zero]
    · intro h; exact absurd hj h
  have hexp : (∫ x in -(p.L / 2)..(p.L / 2), (F x - S x) ^ 2) =
      (∫ x in -(p.L / 2)..(p.L / 2), (F x) ^ 2) - p.L * ∑ j ∈ Finset.range M, (c j) ^ 2 := by
    have hiF2 : IntervalIntegrable (fun x => (F x) ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
      (hF.pow 2).intervalIntegrable_of_Icc (by linarith)
    have hiFS : IntervalIntegrable (fun x => 2 * (F x * S x)) volume (-(p.L / 2)) (p.L / 2) :=
      (continuousOn_const.mul (hF.mul hS_cont.continuousOn)).intervalIntegrable_of_Icc (by linarith)
    have hiS2 : IntervalIntegrable (fun x => (S x) ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
      (hS_cont.pow 2).intervalIntegrable _ _
    have hrew : (fun x => (F x - S x) ^ 2) = fun x => (F x) ^ 2 - 2 * (F x * S x) + (S x) ^ 2 :=
      funext fun _ => by ring
    rw [hrew, intervalIntegral.integral_add (hiF2.sub hiFS) hiS2,
      intervalIntegral.integral_sub hiF2 hiFS, intervalIntegral.integral_const_mul, hFS, hSS]
    ring
  rw [hexp] at hnn
  exact (le_div_iff₀ hL).mpr (by linarith)

private lemma mu_mul_integral_mode_eq {p : Model} (hL : 0 < p.L) {F F' F'' : ℝ → ℝ}
    (h1 : ∀ x ∈ Icc (-(p.L / 2)) (p.L / 2), HasDerivAt F (F' x) x)
    (h2 : ∀ x ∈ Icc (-(p.L / 2)) (p.L / 2), HasDerivAt F' (F'' x) x)
    (hF'_cont : ContinuousOn F' (Icc (-(p.L / 2)) (p.L / 2)))
    (hF''_cont : ContinuousOn F'' (Icc (-(p.L / 2)) (p.L / 2)))
    (hbd_lo : F' (-(p.L / 2)) = 0) (hbd_hi : F' (p.L / 2) = 0) (j : ℕ) :
    μ p j * (∫ x in -(p.L / 2)..(p.L / 2), F x * mode p j x) =
      -(∫ x in -(p.L / 2)..(p.L / 2), F'' x * mode p j x) := by
  by_cases hj : j = 0
  · subst hj; rw [mu_zero, zero_mul]
    have hm : ∀ x, mode p 0 x = 1 := fun _ => by simp [mode]
    simp_rw [hm, mul_one]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => h2 x (by rwa [uIcc_of_le (by linarith)] at hx))
      (hF''_cont.intervalIntegrable_of_Icc (by linarith))
    rw [hftc, hbd_hi, hbd_lo, sub_self, neg_zero]
  · set w_j : ℝ := (j : ℝ) * Real.pi / p.L
    have hw_pos : 0 < w_j := by positivity
    have hμ_eq : μ p j = w_j ^ 2 := rfl
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -(p.L / 2)) (b := p.L / 2)
      (u := F) (u' := F') (v := fun x => sinMode p j x / w_j) (v' := mode p j)
      (fun x hx => h1 x (by rwa [uIcc_of_le (by linarith)] at hx))
      (fun x _ => ((hasDerivAt_sinMode p j x).div_const w_j).congr_deriv
        (by dsimp only [w_j]; field_simp [hL.ne', Nat.cast_ne_zero.mpr hj, Real.pi_ne_zero]))
      (hF'_cont.intervalIntegrable_of_Icc (by linarith))
      ((continuous_mode p j).intervalIntegrable _ _)
    obtain ⟨hs_lo, hs_hi⟩ := sinMode_endpoints p hL j
    rw [hs_hi, hs_lo, zero_div, mul_zero, mul_zero, sub_self, zero_sub] at hibp1
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -(p.L / 2)) (b := p.L / 2)
      (u := F') (u' := F'') (v := fun x => -(mode p j x / w_j)) (v' := sinMode p j)
      (fun x hx => h2 x (by rwa [uIcc_of_le (by linarith)] at hx))
      (fun x _ => (((hasDerivAt_mode p j x).div_const w_j).neg).congr_deriv
        (by dsimp only [w_j]; field_simp [hL.ne', Nat.cast_ne_zero.mpr hj, Real.pi_ne_zero]))
      (hF''_cont.intervalIntegrable_of_Icc (by linarith))
      ((continuous_sinMode p j).intervalIntegrable _ _)
    rw [hbd_hi, hbd_lo, zero_mul, zero_mul, sub_self, zero_sub] at hibp2
    have h1' : ∫ x in -(p.L / 2)..(p.L / 2), F x * mode p j x =
        -(1 / w_j) * ∫ x in -(p.L / 2)..(p.L / 2), F' x * sinMode p j x := by
      rw [hibp1]
      have : (fun x => F' x * (sinMode p j x / w_j)) = fun x => (1 / w_j) * (F' x * sinMode p j x) :=
        funext fun _ => by ring
      rw [this, intervalIntegral.integral_const_mul]; ring
    have h2' : ∫ x in -(p.L / 2)..(p.L / 2), F' x * sinMode p j x =
        (1 / w_j) * ∫ x in -(p.L / 2)..(p.L / 2), F'' x * mode p j x := by
      rw [hibp2]
      have : (fun x => F'' x * -(mode p j x / w_j)) = fun x => -(1 / w_j) * (F'' x * mode p j x) :=
        funext fun _ => by ring
      rw [this, intervalIntegral.integral_const_mul]; ring
    rw [hμ_eq, h1', h2']; field_simp [hw_pos.ne']

/-! ### 2. Finite-mode derivative bounds, uniform convergence, and `L²` helpers -/

private lemma finite_mode_deriv_bounds {p : Model} (hL : 0 < p.L) {y d : X}
    (hd : lap p y d) (N : ℕ) (hN : 1 ≤ N) :
    let v : ℝ → ℝ := value p (proj N y)
    let v' : ℝ → ℝ := sinPartial p y N
    let v'' : ℝ → ℝ := fun x => -(∑ j ∈ Finset.range N, μ p j * coef p y j * mode p j x)
    let C₁ : ℝ := Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)
    (∀ x, HasDerivAt v (v' x) x) ∧
    (∀ x, HasDerivAt v' (v'' x) x) ∧
    v' (-(p.L / 2)) = 0 ∧ v' (p.L / 2) = 0 ∧
    (∀ x, |v x| ≤ C₁ * ‖y‖) ∧
    (∀ x, |v' x| ≤ C₁ * ‖d‖) ∧
    (∫ x in -(p.L / 2)..(p.L / 2), (v'' x) ^ 2) / p.L ≤ ‖d‖ ^ 2 := by
  intro v v' v'' C₁
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hv_d : ∀ x, HasDerivAt v (v' x) x := fun x => hasDerivAt_value_proj p y hN x
  have hv'_d : ∀ x, HasDerivAt v' (v'' x) x := fun x => by
    change HasDerivAt (fun t => ∑ j ∈ Finset.range N, -(j * Real.pi / p.L) * coef p y j * sinMode p j t)
      (-(∑ j ∈ Finset.range N, μ p j * coef p y j * mode p j x)) x
    have hs := HasDerivAt.fun_sum (u := Finset.range N) fun j _ =>
      (hasDerivAt_sinMode p j x).const_mul (-(j * Real.pi / p.L) * coef p y j)
    refine hs.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold μ; ring
  have hbd_lo : v' (-(p.L / 2)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [(sinMode_endpoints p hL j).1, mul_zero]
  have hbd_hi : v' (p.L / 2) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [(sinMode_endpoints p hL j).2, mul_zero]
  have hv_bd : ∀ x, |v x| ≤ C₁ * ‖y‖ := fun x => by
    have h1 := value_abs_le hL (proj N y) x
    have hge : Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) ≤ C₁ := by
      dsimp only [C₁]
      have h1_le : 1 ≤ 1 + (μ p 1)⁻¹ := by linarith [inv_pos.mpr hμ1]
      calc Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)
          = Real.sqrt 2 * 1 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) := by ring
        _ ≤ Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) := by gcongr
    exact h1.trans (mul_le_mul hge (norm_proj_le N y) (norm_nonneg _) (by positivity))
  have hv'_bd : ∀ x, |v' x| ≤ C₁ * ‖d‖ := fun x => by
    change |∑ j ∈ Finset.range N, -(j * Real.pi / p.L) * coef p y j * sinMode p j x| ≤ C₁ * ‖d‖
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum1 : ∑ j ∈ Finset.range N, |-(j * Real.pi / p.L) * coef p y j * sinMode p j x| ≤
        Real.sqrt 2 * (1 + (μ p 1)⁻¹) * ∑ j ∈ Finset.range N, (q p j)⁻¹ * |d j| := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ j * Real.pi / p.L)]
      have hcoef : (j * Real.pi / p.L) * |coef p y j| ≤ (1 + (μ p 1)⁻¹) * ((q p j)⁻¹ * |d j|) := by
        by_cases hj : j = 0
        · subst hj; simp only [Nat.cast_zero, zero_mul, zero_div]
          exact mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr (q_pos p 0).le) (abs_nonneg _))
        · unfold coef
          have hd_eq : μ p j * |y j| = |d j| := by
            have := congrArg abs (hd j)
            rw [abs_mul, abs_neg, abs_of_nonneg (mu_nonneg p j)] at this
            exact this.symm
          have hω : (j * Real.pi / p.L : ℝ) = Real.sqrt (μ p j) := by
            unfold μ; rw [Real.sqrt_sq (by positivity)]
          have hμ_pos : 0 < μ p j := mu_pos hL (Nat.pos_of_ne_zero hj)
          have hq_pos : 0 < q p j := q_pos p j
          have h1 : Real.sqrt (μ p j) / Real.sqrt (q p j) ≤ 1 :=
            (div_le_one (Real.sqrt_pos.mpr hq_pos)).mpr (Real.sqrt_le_sqrt (by unfold q; linarith))
          have hq_le : q p j ≤ (1 + (μ p 1)⁻¹) * μ p j := by
            unfold q
            have : 1 ≤ (μ p 1)⁻¹ * μ p j := by
              rw [show (μ p 1)⁻¹ * μ p j = μ p j / μ p 1 by ring]
              exact (one_le_div hμ1).mpr (mu_one_le (Nat.pos_of_ne_zero hj))
            linarith
          have hinv_le : (μ p j)⁻¹ ≤ (1 + (μ p 1)⁻¹) * (q p j)⁻¹ := by
            rw [show (1 + (μ p 1)⁻¹) * (q p j)⁻¹ = (1 + (μ p 1)⁻¹) / q p j by ring,
              inv_eq_one_div, div_le_div_iff₀ hμ_pos hq_pos]; linarith
          rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hq_pos), hω]
          calc Real.sqrt (μ p j) * (|y j| / Real.sqrt (q p j))
              = (Real.sqrt (μ p j) / Real.sqrt (q p j)) * |y j| := by ring
            _ ≤ 1 * |y j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ = (μ p j)⁻¹ * |d j| := by rw [one_mul, ← hd_eq]; field_simp [hμ_pos.ne']
            _ ≤ (1 + (μ p 1)⁻¹) * (q p j)⁻¹ * |d j| :=
                mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
            _ = _ := by ring
      calc (j * Real.pi / p.L) * |coef p y j| * |sinMode p j x|
          ≤ ((j * Real.pi / p.L) * |coef p y j|) * Real.sqrt 2 :=
            mul_le_mul_of_nonneg_left (sinMode_abs_le p j x) (by positivity)
        _ ≤ Real.sqrt 2 * (1 + (μ p 1)⁻¹) * ((q p j)⁻¹ * |d j|) := by
            nlinarith [Real.sqrt_nonneg 2]
    have hcs : ∑ j ∈ Finset.range N, (q p j)⁻¹ * |d j| ≤
        Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖d‖ := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun j => (q p j)⁻¹) (fun j => |d j|)
      simp_rw [sq_abs] at h1
      have hsq : ∑ j ∈ Finset.range N, (q p j)⁻¹ ^ 2 ≤ ∑' j : ℕ, (q p j)⁻¹ :=
        (Finset.sum_le_sum fun j _ => by
          have h := inv_le_one_of_one_le₀ (q_ge_one p j)
          have hp := inv_nonneg.mpr (q_pos p j).le
          nlinarith).trans ((summable_inv_q hL).sum_le_tsum _ fun _ _ => inv_nonneg.mpr (q_pos p _).le)
      have hdsq : ∑ j ∈ Finset.range N, (d j) ^ 2 ≤ ‖d‖ ^ 2 := by
        rw [norm_sq_eq_tsum]; exact (summable_sq d).sum_le_tsum _ fun _ _ => sq_nonneg _
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun j _ => mul_nonneg (inv_nonneg.mpr (q_pos p j).le) (abs_nonneg _)),
        ← Real.sqrt_sq (norm_nonneg d), ← Real.sqrt_mul (tsum_nonneg fun _ => inv_nonneg.mpr (q_pos p _).le)]
      exact Real.sqrt_le_sqrt (h1.trans (mul_le_mul hsq hdsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (tsum_nonneg fun _ => inv_nonneg.mpr (q_pos p _).le)))
    exact hsum1.trans ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by dsimp only [C₁]; ring))
  have hv''_L2 : (∫ x in -(p.L / 2)..(p.L / 2), (v'' x) ^ 2) / p.L ≤ ‖d‖ ^ 2 := by
    have hrew : (fun x => (v'' x) ^ 2) = fun x =>
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (μ p j * coef p y j) * (μ p k * coef p y k) * (mode p j x * mode p k x) :=
      funext fun x => by
        dsimp only [v'']; rw [neg_sq, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, intervalIntegral_finset_sum'
      (f := fun j x => ∑ k ∈ Finset.range N, (μ p j * coef p y j) * (μ p k * coef p y k) *
        (mode p j x * mode p k x)) _ fun j _ =>
      (continuous_finset_sum' _ fun k _ => continuous_const.mul
        ((continuous_mode p j).mul (continuous_mode p k))).intervalIntegrable _ _]
    have hsum : (∑ j ∈ Finset.range N, ∫ x in -(p.L / 2)..(p.L / 2),
        ∑ k ∈ Finset.range N, (μ p j * coef p y j) * (μ p k * coef p y k) *
          (mode p j x * mode p k x)) / p.L =
        ∑ j ∈ Finset.range N, (μ p j * coef p y j) ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [intervalIntegral_finset_sum'
        (f := fun k x => (μ p j * coef p y j) * (μ p k * coef p y k) * (mode p j x * mode p k x)) _ fun k _ =>
        (continuous_const.mul ((continuous_mode p j).mul (continuous_mode p k))).intervalIntegrable _ _]
      rw [Finset.sum_eq_single j]
      · rw [intervalIntegral.integral_const_mul, integral_mode_sq_eq hL j]; field_simp [hL.ne']
      · intro k _ hk; rw [intervalIntegral.integral_const_mul, integral_mode_orth_eq hL hk.symm, mul_zero]
      · intro h; exact absurd hj h
    rw [hsum, norm_sq_eq_tsum]
    refine (Finset.sum_le_sum fun j _ => ?_).trans
      ((summable_sq d).sum_le_tsum _ fun _ _ => sq_nonneg _)
    unfold coef
    rw [show μ p j * (y j / Real.sqrt (q p j)) = (μ p j * y j) / Real.sqrt (q p j) by ring,
      div_pow, Real.sq_sqrt (q_pos p j).le, show μ p j * y j = -d j by linarith [hd j], neg_sq]
    exact div_le_self (sq_nonneg _) (q_ge_one p j)
  exact ⟨hv_d, hv'_d, hbd_lo, hbd_hi, hv_bd, hv'_bd, hv''_L2⟩

private lemma tendsto_value_proj_unif {p : Model} (hL : 0 < p.L) (u : X) :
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

private lemma L2_tri {p : Model} (hL : 0 < p.L) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (f x + g x) ^ 2) / p.L) ≤
      Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (f x) ^ 2) / p.L) +
      Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (g x) ^ 2) / p.L) := by
  set A := Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (f x) ^ 2) / p.L)
  set B := Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (g x) ^ 2) / p.L)
  set c := (∫ x in -(p.L / 2)..(p.L / 2), f x * g x) / p.L
  have hAnn : 0 ≤ (∫ x in -(p.L / 2)..(p.L / 2), (f x) ^ 2) / p.L :=
    div_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _) hL.le
  have hBnn : 0 ≤ (∫ x in -(p.L / 2)..(p.L / 2), (g x) ^ 2) / p.L :=
    div_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _) hL.le
  have hA2 : A ^ 2 = (∫ x in -(p.L / 2)..(p.L / 2), (f x) ^ 2) / p.L := Real.sq_sqrt hAnn
  have hB2 : B ^ 2 = (∫ x in -(p.L / 2)..(p.L / 2), (g x) ^ 2) / p.L := Real.sq_sqrt hBnn
  have hcs : c ≤ A * B := by
    have hq : ∀ t : ℝ, 0 ≤ A ^ 2 + 2 * t * c + t ^ 2 * B ^ 2 := fun t => by
      have h0 : 0 ≤ (∫ x in -(p.L / 2)..(p.L / 2), (f x + t * g x) ^ 2) / p.L :=
        div_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _) hL.le
      have hrw : (fun x => (f x + t * g x) ^ 2) = fun x => (f x) ^ 2 + (2 * t) * (f x * g x) + t ^ 2 * (g x) ^ 2 :=
        funext fun _ => by ring
      have hi1 : IntervalIntegrable (fun x => (f x) ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
        (hf.pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => (2 * t) * (f x * g x)) volume (-(p.L / 2)) (p.L / 2) :=
        (continuous_const.mul (hf.mul hg)).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun x => t ^ 2 * (g x) ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
        (continuous_const.mul (hg.pow 2)).intervalIntegrable _ _
      have hadd1 := intervalIntegral.integral_add (f := fun x => (f x) ^ 2 + (2 * t) * (f x * g x))
        (g := fun x => t ^ 2 * (g x) ^ 2) (hi1.add hi2) hi3
      have hadd2 := intervalIntegral.integral_add (f := fun x => (f x) ^ 2)
        (g := fun x => (2 * t) * (f x * g x)) hi1 hi2
      rw [hrw, hadd1, hadd2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
      rw [hA2, hB2]; dsimp only [c]; ring_nf at h0 ⊢; exact h0
    by_cases hB : B = 0
    · by_contra hgt; push Not at hgt; rw [hB, mul_zero] at hgt
      have h0 := hq (-(A ^ 2 + 1) / (2 * c))
      have hev : A ^ 2 + 2 * (-(A ^ 2 + 1) / (2 * c)) * c + (-(A ^ 2 + 1) / (2 * c)) ^ 2 * B ^ 2 = -1 := by
        rw [hB]; field_simp [hgt.ne']; ring
      linarith
    · have hBp : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB)
      have h0 := mul_le_mul_of_nonneg_right (hq (-c / B ^ 2)) (sq_pos_of_pos hBp).le
      have hc : (A ^ 2 + 2 * (-c / B ^ 2) * c + (-c / B ^ 2) ^ 2 * B ^ 2) * B ^ 2 =
          A ^ 2 * B ^ 2 - c ^ 2 := by field_simp [hBp.ne']; ring
      rw [zero_mul, hc] at h0
      by_contra hlt; push Not at hlt
      have : (A * B) ^ 2 < c ^ 2 := by
        have hnn : 0 ≤ A * B := mul_nonneg (Real.sqrt_nonneg _) hBp.le
        nlinarith
      nlinarith
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  have hrw : (fun x => (f x + g x) ^ 2) = fun x => (f x) ^ 2 + 2 * (f x * g x) + (g x) ^ 2 :=
    funext fun _ => by ring
  have hi1 : IntervalIntegrable (fun x => (f x) ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
    (hf.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => 2 * (f x * g x)) volume (-(p.L / 2)) (p.L / 2) :=
    (continuous_const.mul (hf.mul hg)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun x => (g x) ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
    (hg.pow 2).intervalIntegrable _ _
  rw [hrw, intervalIntegral.integral_add (f := fun x => (f x) ^ 2 + 2 * (f x * g x))
    (g := fun x => (g x) ^ 2) (hi1.add hi2) hi3,
    intervalIntegral.integral_add (f := fun x => (f x) ^ 2) (g := fun x => 2 * (f x * g x)) hi1 hi2,
    intervalIntegral.integral_const_mul]
  have hdiv : (((∫ x in -(p.L / 2)..(p.L / 2), (f x) ^ 2) +
      2 * ∫ x in -(p.L / 2)..(p.L / 2), f x * g x) +
      ∫ x in -(p.L / 2)..(p.L / 2), (g x) ^ 2) / p.L = A ^ 2 + 2 * c + B ^ 2 := by
    rw [hA2, hB2]; dsimp only [c]; ring_nf
  rw [hdiv]; nlinarith

private lemma L2_const_le {p : Model} (hL : 0 < p.L) {f : ℝ → ℝ} {c : ℝ}
    (hf : Continuous f) (hc : 0 ≤ c) (hbd : ∀ x, |f x| ≤ c) :
    Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (f x) ^ 2) / p.L) ≤ c := by
  rw [← Real.sqrt_sq hc]; refine Real.sqrt_le_sqrt ?_
  rw [div_le_iff₀ hL]
  calc ∫ x in -(p.L / 2)..(p.L / 2), (f x) ^ 2
      ≤ ∫ _x in -(p.L / 2)..(p.L / 2), c ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith) ((hf.pow 2).intervalIntegrable _ _)
          intervalIntegrable_const fun x _ => by
            rw [← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2
    _ = c ^ 2 * p.L := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma L2_mul_const_le {p : Model} (hL : 0 < p.L) {f g : ℝ → ℝ} {c : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hc : 0 ≤ c) (hbd : ∀ x, |f x| ≤ c) :
    Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (f x * g x) ^ 2) / p.L) ≤
      c * Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (g x) ^ 2) / p.L) := by
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]; refine Real.sqrt_le_sqrt ?_
  rw [show c ^ 2 * ((∫ x in -(p.L / 2)..(p.L / 2), (g x) ^ 2) / p.L) =
      (∫ x in -(p.L / 2)..(p.L / 2), c ^ 2 * (g x) ^ 2) / p.L by
    rw [intervalIntegral.integral_const_mul]; ring]
  exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (by linarith)
    (((hf.mul hg).pow 2).intervalIntegrable _ _) ((continuous_const.mul (hg.pow 2)).intervalIntegrable _ _)
    fun x _ => by
      rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2) hL.le

/-! ### 3. Finite-`N` IBP bound and `prod_mem_X2_of_lap` -/

private lemma L2_tri4 {p : Model} (hL : 0 < p.L) {a b c d : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (a x + b x + c x + d x) ^ 2) / p.L) ≤
      Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (a x) ^ 2) / p.L) +
      Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (b x) ^ 2) / p.L) +
      Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (c x) ^ 2) / p.L) +
      Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (d x) ^ 2) / p.L) := by
  have h1 := L2_tri hL (f := fun x => a x + b x + c x) (g := d) ((ha.add hb).add hc) hd
  have h2 := L2_tri hL (f := fun x => a x + b x) (g := c) (ha.add hb) hc
  have h3 := L2_tri hL (f := a) (g := b) ha hb
  linarith [h1, h2, h3]

private lemma L2_dd_pair_le {p : Model} (hL : 0 < p.L) {u'' v'' : ℝ → ℝ} {du dv : X}
    (hu'' : Continuous u'') (hv'' : Continuous v'')
    (hu_L2 : (∫ x in -(p.L / 2)..(p.L / 2), (u'' x) ^ 2) / p.L ≤ ‖du‖ ^ 2)
    (hv_L2 : (∫ x in -(p.L / 2)..(p.L / 2), (v'' x) ^ 2) / p.L ≤ ‖dv‖ ^ 2) :
    Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), ‖((u'' x, v'' x, (0 : ℝ)) : ℝ × ℝ × ℝ)‖ ^ 2) / p.L) ≤
      ‖du‖ + ‖dv‖ := by
  have hc : Continuous fun x => ‖((u'' x, v'' x, (0 : ℝ)) : ℝ × ℝ × ℝ)‖ :=
    (hu''.prodMk (hv''.prodMk continuous_const)).norm
  have hpt : ∀ x, ‖((u'' x, v'' x, (0 : ℝ)) : ℝ × ℝ × ℝ)‖ ^ 2 ≤ (u'' x) ^ 2 + (v'' x) ^ 2 := fun x => by
    change (max |u'' x| (max |v'' x| (0 : ℝ))) ^ 2 ≤ _
    rw [max_eq_left (abs_nonneg (v'' x))]
    rcases max_choice |u'' x| |v'' x| with h | h <;> rw [h, sq_abs]
    · linarith [sq_nonneg (v'' x)]
    · linarith [sq_nonneg (u'' x)]
  have hi : (∫ x in -(p.L / 2)..(p.L / 2), ‖((u'' x, v'' x, (0 : ℝ)) : ℝ × ℝ × ℝ)‖ ^ 2) / p.L ≤
      ‖du‖ ^ 2 + ‖dv‖ ^ 2 := by
    calc _ ≤ (∫ x in -(p.L / 2)..(p.L / 2), (u'' x) ^ 2 + (v'' x) ^ 2) / p.L :=
          div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (by linarith)
            ((hc.pow 2).intervalIntegrable _ _)
            (((hu''.pow 2).add (hv''.pow 2)).intervalIntegrable _ _) fun x _ => hpt x) hL.le
      _ = (∫ x in -(p.L / 2)..(p.L / 2), (u'' x) ^ 2) / p.L +
          (∫ x in -(p.L / 2)..(p.L / 2), (v'' x) ^ 2) / p.L := by
          rw [intervalIntegral.integral_add (f := fun x => (u'' x) ^ 2) (g := fun x => (v'' x) ^ 2)
            ((hu''.pow 2).intervalIntegrable _ _) ((hv''.pow 2).intervalIntegrable _ _)]; ring
      _ ≤ ‖du‖ ^ 2 + ‖dv‖ ^ 2 := add_le_add hu_L2 hv_L2
  rw [← Real.sqrt_sq (add_nonneg (norm_nonneg du) (norm_nonneg dv))]
  exact Real.sqrt_le_sqrt (hi.trans (by nlinarith [norm_nonneg du, norm_nonneg dv]))

private lemma L2_clm_mul_le {p : Model} (hL : 0 < p.L)
    {A : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ} {γ'' : ℝ → ℝ × ℝ × ℝ} {φN : ℝ → ℝ}
    {M₁ Cφ D : ℝ} (hM₁ : 0 ≤ M₁) (hCφ : 0 ≤ Cφ)
    (hA : Continuous A) (hγ : Continuous γ'') (hφ : Continuous φN)
    (hA_bd : ∀ x, ‖A x‖ ≤ M₁) (hφ_bd : ∀ x, |φN x| ≤ Cφ)
    (hγ_L2 : Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), ‖γ'' x‖ ^ 2) / p.L) ≤ D) :
    Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (A x (γ'' x) * φN x) ^ 2) / p.L) ≤ M₁ * D * Cφ := by
  calc _ ≤ Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (M₁ * Cφ * ‖γ'' x‖) ^ 2) / p.L) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (by linarith)
          ((((hA.clm_apply hγ).mul hφ).pow 2).intervalIntegrable _ _)
          (((continuous_const.mul hγ.norm).pow 2).intervalIntegrable _ _) fun x _ => by
            change (A x (γ'' x) * φN x) ^ 2 ≤ (M₁ * Cφ * ‖γ'' x‖) ^ 2
            rw [← sq_abs (A x (γ'' x) * φN x)]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            rw [abs_mul]
            have h1 : |A x (γ'' x)| ≤ M₁ * ‖γ'' x‖ :=
              ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA_bd x) (norm_nonneg _))
            exact (mul_le_mul h1 (hφ_bd x) (abs_nonneg _) (by positivity)).trans_eq (by ring)) hL.le)
    _ = M₁ * Cφ * Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), ‖γ'' x‖ ^ 2) / p.L) := by
        have : (fun x => (M₁ * Cφ * ‖γ'' x‖) ^ 2) = fun x => (M₁ * Cφ) ^ 2 * ‖γ'' x‖ ^ 2 :=
          funext fun _ => by ring
        rw [this, intervalIntegral.integral_const_mul, mul_div_assoc,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ M₁ * Cφ * D := mul_le_mul_of_nonneg_left hγ_L2 (by positivity)
    _ = M₁ * D * Cφ := by ring

private lemma L2_term1_le {p : Model} (hL : 0 < p.L)
    {B : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ} {γ' : ℝ → ℝ × ℝ × ℝ} {φN : ℝ → ℝ}
    {M₂ G₁ Cφ : ℝ} (hM₂ : 0 ≤ M₂) (hG₁ : 0 ≤ G₁) (hCφ : 0 ≤ Cφ)
    (hB : Continuous B) (hγ : Continuous γ') (hφ : Continuous φN)
    (hB_bd : ∀ x, ‖B x‖ ≤ M₂) (hγ_bd : ∀ x, ‖γ' x‖ ≤ G₁) (hφ_bd : ∀ x, |φN x| ≤ Cφ) :
    Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (B x (γ' x) (γ' x) * φN x) ^ 2) / p.L) ≤
      M₂ * G₁ ^ 2 * Cφ :=
  L2_const_le hL (((hB.clm_apply hγ).clm_apply hγ).mul hφ) (by positivity) fun x => by
    rw [abs_mul]
    have h4 : |B x (γ' x) (γ' x)| ≤ M₂ * G₁ ^ 2 := by
      change ‖B x (γ' x) (γ' x)‖ ≤ _
      calc _ ≤ ‖B x (γ' x)‖ * ‖γ' x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖B x‖ * ‖γ' x‖) * ‖γ' x‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (M₂ * G₁) * G₁ := by have h1 := hB_bd x; have h2 := hγ_bd x; gcongr
        _ = _ := by ring
    exact mul_le_mul h4 (hφ_bd x) (abs_nonneg _) (by positivity)

private lemma L2_term3_le {p : Model} (hL : 0 < p.L)
    {g' φ' : ℝ → ℝ} {M₁ G₁ Dφ : ℝ} (hM₁ : 0 ≤ M₁) (hG₁ : 0 ≤ G₁) (hDφ : 0 ≤ Dφ)
    (hg' : Continuous g') (hφ' : Continuous φ')
    (hg'_bd : ∀ x, |g' x| ≤ M₁ * G₁) (hφ'_bd : ∀ x, |φ' x| ≤ Dφ) :
    Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (2 * g' x * φ' x) ^ 2) / p.L) ≤
      2 * M₁ * G₁ * Dφ :=
  L2_const_le hL ((continuous_const.mul hg').mul hφ') (by positivity) fun x => by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hg'_bd x) (by norm_num)) (hφ'_bd x)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma comp_c2_ibp_bound {p : Model} (hL : 0 < p.L) {r : Reaction}
    {γ γ' γ'' : ℝ → ℝ × ℝ × ℝ} {φN φN' φN'' : ℝ → ℝ}
    {R M₀ M₁ M₂ G₁ Dγ Cφ Dφ Dφ2 : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hG₁ : 0 ≤ G₁) (hDγ : 0 ≤ Dγ) (hCφ : 0 ≤ Cφ) (hDφ : 0 ≤ Dφ)
    (hγ_d : ∀ x, HasDerivAt γ (γ' x) x) (hγ'_d : ∀ x, HasDerivAt γ' (γ'' x) x)
    (hφ_d : ∀ x, HasDerivAt φN (φN' x) x) (hφ'_d : ∀ x, HasDerivAt φN' (φN'' x) x)
    (hc_γ'' : Continuous γ'') (hc_φ'' : Continuous φN'')
    (hγ_lo : γ' (-(p.L / 2)) = 0) (hγ_hi : γ' (p.L / 2) = 0)
    (hφ_lo : φN' (-(p.L / 2)) = 0) (hφ_hi : φN' (p.L / 2) = 0)
    (hγ_mem : ∀ x, (γ x).1 ∈ Icc (-R) R ∧ (γ x).2.1 ∈ Icc (-R) R)
    (hγ_eq3 : ∀ x, (γ x).2.2 = 0)
    (hγ'_bd : ∀ x, ‖γ' x‖ ≤ G₁)
    (hγ''_L2 : Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), ‖γ'' x‖ ^ 2) / p.L) ≤ Dγ)
    (hφ_bd : ∀ x, |φN x| ≤ Cφ) (hφ'_bd : ∀ x, |φN' x| ≤ Dφ)
    (hφ''_L2 : (∫ x in -(p.L / 2)..(p.L / 2), (φN'' x) ^ 2) / p.L ≤ Dφ2 ^ 2) (hDφ2 : 0 ≤ Dφ2)
    (hr_cd : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, ContDiffAt ℝ 2 r (z₁, z₂, 0))
    (hr0 : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, |r (z₁, z₂, 0)| ≤ M₀)
    (hr1 : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, ‖fderiv ℝ r (z₁, z₂, 0)‖ ≤ M₁)
    (hr2 : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, ‖fderiv ℝ (fderiv ℝ r) (z₁, z₂, 0)‖ ≤ M₂)
    (M : ℕ) :
    let wN : ℝ → ℝ := fun x => r (γ x) * φN x
    ∑ j ∈ Finset.range M, (μ p j * ((∫ x in -(p.L / 2)..(p.L / 2), wN x * mode p j x) / p.L)) ^ 2 ≤
      (M₂ * G₁ ^ 2 * Cφ + M₁ * Dγ * Cφ + 2 * M₁ * G₁ * Dφ + M₀ * Dφ2) ^ 2 := by
  intro wN
  have hγ_pt : ∀ x, γ x = ((γ x).1, (γ x).2.1, 0) := fun x => by
    ext
    · rfl
    · rfl
    · exact hγ_eq3 x
  have hcd_x : ∀ x, ContDiffAt ℝ 2 r (γ x) := fun x => by
    rw [hγ_pt x]; exact hr_cd _ (hγ_mem x).1 _ (hγ_mem x).2
  let gN : ℝ → ℝ := fun x => r (γ x)
  let gN' : ℝ → ℝ := fun x => fderiv ℝ r (γ x) (γ' x)
  let gN'' : ℝ → ℝ := fun x => fderiv ℝ (fderiv ℝ r) (γ x) (γ' x) (γ' x) + fderiv ℝ r (γ x) (γ'' x)
  have hg1 : ∀ x, HasDerivAt gN (gN' x) x := fun x =>
    ((hcd_x x).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x (hγ_d x)
  have hg2 : ∀ x, HasDerivAt gN' (gN'' x) x := fun x => by
    have hfr := ((hcd_x x).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
    exact (hfr.hasFDerivAt.comp_hasDerivAt x (hγ_d x)).clm_apply (hγ'_d x)
  let wN' : ℝ → ℝ := fun x => gN' x * φN x + gN x * φN' x
  let wN'' : ℝ → ℝ := fun x => gN'' x * φN x + 2 * gN' x * φN' x + gN x * φN'' x
  have hw1 : ∀ x ∈ Icc (-(p.L / 2)) (p.L / 2), HasDerivAt wN (wN' x) x := fun x _ => (hg1 x).mul (hφ_d x)
  have hw2 : ∀ x ∈ Icc (-(p.L / 2)) (p.L / 2), HasDerivAt wN' (wN'' x) x := fun x _ =>
    (((hg2 x).mul (hφ_d x)).add ((hg1 x).mul (hφ'_d x))).congr_deriv (by dsimp only [wN'']; ring)
  have hc_g : Continuous gN := continuous_iff_continuousAt.mpr fun x => (hg1 x).continuousAt
  have hc_g' : Continuous gN' := continuous_iff_continuousAt.mpr fun x => (hg2 x).continuousAt
  have hc_γ : Continuous γ := continuous_iff_continuousAt.mpr fun x => (hγ_d x).continuousAt
  have hc_γ' : Continuous γ' := continuous_iff_continuousAt.mpr fun x => (hγ'_d x).continuousAt
  have hc_φ : Continuous φN := continuous_iff_continuousAt.mpr fun x => (hφ_d x).continuousAt
  have hc_φ' : Continuous φN' := continuous_iff_continuousAt.mpr fun x => (hφ'_d x).continuousAt
  have hc_fr2 : Continuous (fun x => fderiv ℝ (fderiv ℝ r) (γ x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      ContinuousAt.comp (g := fderiv ℝ (fderiv ℝ r)) (f := γ)
        ((((hcd_x x).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_right
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt) hc_γ.continuousAt
  have hc_fr1 : Continuous (fun x => fderiv ℝ r (γ x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      ContinuousAt.comp (g := fderiv ℝ r) (f := γ)
        (((hcd_x x).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt) hc_γ.continuousAt
  have hc_g1 : Continuous fun x => fderiv ℝ (fderiv ℝ r) (γ x) (γ' x) (γ' x) :=
    (hc_fr2.clm_apply hc_γ').clm_apply hc_γ'
  have hc_g2 : Continuous fun x => fderiv ℝ r (γ x) (γ'' x) := hc_fr1.clm_apply hc_γ''
  have hc_w' : Continuous wN' := (hc_g'.mul hc_φ).add (hc_g.mul hc_φ')
  have hc_w'' : Continuous wN'' := (((hc_g1.add hc_g2).mul hc_φ).add
    ((continuous_const.mul hc_g').mul hc_φ')).add (hc_g.mul hc_φ'')
  have hbd_lo : wN' (-(p.L / 2)) = 0 := by simp [wN', gN', hγ_lo, hφ_lo]
  have hbd_hi : wN' (p.L / 2) = 0 := by simp [wN', gN', hγ_hi, hφ_hi]
  have hibp_sum : ∑ j ∈ Finset.range M,
      (μ p j * ((∫ x in -(p.L / 2)..(p.L / 2), wN x * mode p j x) / p.L)) ^ 2 ≤
      (∫ x in -(p.L / 2)..(p.L / 2), (wN'' x) ^ 2) / p.L := by
    have heq : ∑ j ∈ Finset.range M,
        (μ p j * ((∫ x in -(p.L / 2)..(p.L / 2), wN x * mode p j x) / p.L)) ^ 2 =
        ∑ j ∈ Finset.range M, ((∫ x in -(p.L / 2)..(p.L / 2), wN'' x * mode p j x) / p.L) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by
        have h := mu_mul_integral_mode_eq hL hw1 hw2 hc_w'.continuousOn hc_w''.continuousOn hbd_lo hbd_hi j
        rw [mul_div_assoc', h, neg_div, neg_sq]
    rw [heq]; exact bessel_mode_le hL hc_w''.continuousOn M
  have ht1 := L2_term1_le hL hM₂ hG₁ hCφ hc_fr2 hc_γ' hc_φ
    (fun x => by rw [hγ_pt x]; exact hr2 _ (hγ_mem x).1 _ (hγ_mem x).2) hγ'_bd hφ_bd
  have ht2 := L2_clm_mul_le hL hM₁ hCφ hc_fr1 hc_γ'' hc_φ
    (fun x => by rw [hγ_pt x]; exact hr1 _ (hγ_mem x).1 _ (hγ_mem x).2) hφ_bd hγ''_L2
  have ht3 := L2_term3_le hL hM₁ hG₁ hDφ hc_g' hc_φ'
    (fun x => ((fderiv ℝ r (γ x)).le_opNorm _).trans
      (mul_le_mul (by rw [hγ_pt x]; exact hr1 _ (hγ_mem x).1 _ (hγ_mem x).2) (hγ'_bd x) (norm_nonneg _) hM₁))
    hφ'_bd
  have ht4 : Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (gN x * φN'' x) ^ 2) / p.L) ≤ M₀ * Dφ2 :=
    (L2_mul_const_le hL hc_g hc_φ'' hM₀ fun x => by
      dsimp only [gN]; rw [hγ_pt x]; exact hr0 _ (hγ_mem x).1 _ (hγ_mem x).2).trans
      (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hφ''_L2).trans_eq (Real.sqrt_sq hDφ2)) hM₀)
  have hsq_w : Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (wN'' x) ^ 2) / p.L) ≤
      M₂ * G₁ ^ 2 * Cφ + M₁ * Dγ * Cφ + 2 * M₁ * G₁ * Dφ + M₀ * Dφ2 := by
    have hrew : wN'' = fun x =>
        fderiv ℝ (fderiv ℝ r) (γ x) (γ' x) (γ' x) * φN x +
        fderiv ℝ r (γ x) (γ'' x) * φN x + 2 * gN' x * φN' x + gN x * φN'' x :=
      funext fun x => by dsimp only [wN'', gN'']; ring
    rw [hrew]
    have h4 := L2_tri4 hL (hc_g1.mul hc_φ) (hc_g2.mul hc_φ)
      (((continuous_const (y := (2 : ℝ))).mul hc_g').mul hc_φ') (hc_g.mul hc_φ'')
    have h4' : Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2),
        (fderiv ℝ (fderiv ℝ r) (γ x) (γ' x) (γ' x) * φN x +
         fderiv ℝ r (γ x) (γ'' x) * φN x + 2 * gN' x * φN' x + gN x * φN'' x) ^ 2) / p.L) ≤
      Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2),
        (fderiv ℝ (fderiv ℝ r) (γ x) (γ' x) (γ' x) * φN x) ^ 2) / p.L) +
      Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (fderiv ℝ r (γ x) (γ'' x) * φN x) ^ 2) / p.L) +
      Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (2 * gN' x * φN' x) ^ 2) / p.L) +
      Real.sqrt ((∫ x in -(p.L / 2)..(p.L / 2), (gN x * φN'' x) ^ 2) / p.L) := h4
    exact h4'.trans (by linarith [ht1, ht2, ht3, ht4])
  exact hibp_sum.trans (by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_w 2
    rwa [Real.sq_sqrt (div_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _) hL.le)] at this)

private lemma prod_finN_ibp_bound {p : Model} (hL : 0 < p.L) {r : Reaction}
    {u v φ du dv dφ : X}
    (hu : lap p u du) (hv : lap p v dv) (hφ : lap p φ dφ)
    {R M₀ M₁ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hC1_u : Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖u‖ < R)
    (hC1_v : Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖v‖ < R)
    (hr_cd : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, ContDiffAt ℝ 2 r (z₁, z₂, 0))
    (hr0 : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, |r (z₁, z₂, 0)| ≤ M₀)
    (hr1 : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, ‖fderiv ℝ r (z₁, z₂, 0)‖ ≤ M₁)
    (hr2 : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, ‖fderiv ℝ (fderiv ℝ r) (z₁, z₂, 0)‖ ≤ M₂)
    (M N : ℕ) (hN : 1 ≤ N) :
    let wN : ℝ → ℝ := fun x => r (value p (proj N u) x, value p (proj N v) x, 0) * value p (proj N φ) x
    let C₁ : ℝ := Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)
    let K_w : ℝ := M₂ * (C₁ * (‖du‖ + ‖dv‖)) ^ 2 * (C₁ * ‖φ‖) +
      M₁ * (‖du‖ + ‖dv‖) * (C₁ * ‖φ‖) +
      2 * M₁ * (C₁ * (‖du‖ + ‖dv‖)) * (C₁ * ‖dφ‖) + M₀ * ‖dφ‖
    ∑ j ∈ Finset.range M, (μ p j * ((∫ x in -(p.L / 2)..(p.L / 2), wN x * mode p j x) / p.L)) ^ 2 ≤
      K_w ^ 2 := by
  intro wN C₁ K_w
  have hC₁_nn : 0 ≤ C₁ := by have := mu_pos hL one_pos; positivity
  obtain ⟨hu1, hu2, hub_lo, hub_hi, hu_bd, hu'_bd, hu''_L2⟩ := finite_mode_deriv_bounds hL hu N hN
  obtain ⟨hv1, hv2, hvb_lo, hvb_hi, hv_bd, hv'_bd, hv''_L2⟩ := finite_mode_deriv_bounds hL hv N hN
  obtain ⟨hφ1, hφ2, hφb_lo, hφb_hi, hφ_bd, hφ'_bd, hφ''_L2⟩ := finite_mode_deriv_bounds hL hφ N hN
  have hc_u'' : Continuous fun x => -(∑ j ∈ Finset.range N, μ p j * coef p u j * mode p j x) :=
    (continuous_finset_sum' _ fun j _ => continuous_const.mul (continuous_mode p j)).neg
  have hc_v'' : Continuous fun x => -(∑ j ∈ Finset.range N, μ p j * coef p v j * mode p j x) :=
    (continuous_finset_sum' _ fun j _ => continuous_const.mul (continuous_mode p j)).neg
  have hc_φ'' : Continuous fun x => -(∑ j ∈ Finset.range N, μ p j * coef p φ j * mode p j x) :=
    (continuous_finset_sum' _ fun j _ => continuous_const.mul (continuous_mode p j)).neg
  exact comp_c2_ibp_bound hL hM₀ hM₁ hM₂ (by positivity) (by positivity) (by positivity) (by positivity)
    (fun x => (hu1 x).prodMk ((hv1 x).prodMk (hasDerivAt_const x 0)))
    (fun x => (hu2 x).prodMk ((hv2 x).prodMk (hasDerivAt_const x 0)))
    hφ1 hφ2 (hc_u''.prodMk (hc_v''.prodMk continuous_const)) hc_φ''
    (by ext <;> simp [hub_lo, hvb_lo]) (by ext <;> simp [hub_hi, hvb_hi])
    hφb_lo hφb_hi
    (fun x => ⟨abs_le.mp ((hu_bd x).trans hC1_u.le), abs_le.mp ((hv_bd x).trans hC1_v.le)⟩)
    (fun _ => rfl)
    (fun x => max_le ((hu'_bd x).trans (by nlinarith [norm_nonneg dv]))
      (max_le ((hv'_bd x).trans (by nlinarith [norm_nonneg du])) (by positivity)))
    (L2_dd_pair_le hL hc_u'' hc_v'' hu''_L2 hv''_L2)
    hφ_bd hφ'_bd hφ''_L2 (norm_nonneg dφ) hr_cd hr0 hr1 hr2 M

/-- Rank-uniform `X²` regularity of a product `r(u, v, 0) * φ` when `u, v, φ ∈ D(Δ)` and `r` is `C²`
on the compact box `[-R, R] × [-R, R] × {0}`. -/
lemma prod_mem_X2_of_lap {p : Model} (hL : 0 < p.L) {r : Reaction}
    {u v φ du dv dφ : X}
    (hu : lap p u du) (hv : lap p v dv) (hφ : lap p φ dφ)
    {R M₀ M₁ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hC1_u : Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖u‖ < R)
    (hC1_v : Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖v‖ < R)
    (hr_cd : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, ContDiffAt ℝ 2 r (z₁, z₂, 0))
    (hr0 : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, |r (z₁, z₂, 0)| ≤ M₀)
    (hr1 : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, ‖fderiv ℝ r (z₁, z₂, 0)‖ ≤ M₁)
    (hr2 : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, ‖fderiv ℝ (fderiv ℝ r) (z₁, z₂, 0)‖ ≤ M₂) :
    let w : ℝ → ℝ := fun x => r (value p u x, value p v x, 0) * value p φ x
    let C₁ : ℝ := Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)
    let K_w : ℝ := M₂ * (C₁ * (‖du‖ + ‖dv‖)) ^ 2 * (C₁ * ‖φ‖) +
      M₁ * (‖du‖ + ‖dv‖) * (C₁ * ‖φ‖) +
      2 * M₁ * (C₁ * (‖du‖ + ‖dv‖)) * (C₁ * ‖dφ‖) + M₀ * ‖dφ‖
    Summable (fun j : ℕ => q p j * (analysis p w j) ^ 2) ∧
    (∑' j : ℕ, q p j * (analysis p w j) ^ 2) ≤ 2 * (M₀ * ‖φ‖) ^ 2 + 2 * K_w ^ 2 := by
  intro w C₁ K_w
  have hC₁_nn : 0 ≤ C₁ := by have := mu_pos hL one_pos; positivity
  have hK0_le : Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) ≤ C₁ := by
    dsimp only [C₁]; nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (∑' j : ℕ, (q p j)⁻¹),
      inv_pos.mpr (mu_pos hL one_pos)]
  have hval_bd : ∀ (y : X) (x : ℝ), |value p y x| ≤ C₁ * ‖y‖ := fun y x =>
    (value_abs_le hL y x).trans (mul_le_mul_of_nonneg_right hK0_le (norm_nonneg y))
  have hsum_le : ∀ M : ℕ, ∑ j ∈ Finset.range M, q p j * (analysis p w j) ^ 2 ≤
      2 * (M₀ * ‖φ‖) ^ 2 + 2 * K_w ^ 2 := fun M => by
    have hunif_u := tendsto_value_proj_unif hL u
    have hunif_v := tendsto_value_proj_unif hL v
    have hunif_φ := tendsto_value_proj_unif hL φ
    have htend_j : ∀ j : ℕ, Tendsto
        (fun N : ℕ => (μ p j * ((∫ x in -(p.L / 2)..(p.L / 2),
          (r (value p (proj N u) x, value p (proj N v) x, 0) * value p (proj N φ) x) * mode p j x) / p.L)) ^ 2)
        atTop (𝓝 ((μ p j * ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L)) ^ 2)) := fun j => by
      have h_int : Tendsto (fun N : ℕ => ∫ x in -(p.L / 2)..(p.L / 2),
          (r (value p (proj N u) x, value p (proj N v) x, 0) * value p (proj N φ) x) * mode p j x)
          atTop (𝓝 (∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x)) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ => M₀ * (C₁ * ‖φ‖) * Real.sqrt 2) ?_ ?_ intervalIntegrable_const ?_
        · refine Eventually.of_forall fun N => ?_
          have hmem_N : ∀ x, value p (proj N u) x ∈ Icc (-R) R ∧ value p (proj N v) x ∈ Icc (-R) R := fun x =>
            ⟨abs_le.mp ((hval_bd _ x).trans ((mul_le_mul_of_nonneg_left (norm_proj_le N u) hC₁_nn).trans hC1_u.le)),
             abs_le.mp ((hval_bd _ x).trans ((mul_le_mul_of_nonneg_left (norm_proj_le N v) hC₁_nn).trans hC1_v.le))⟩
          have hcont_N : Continuous fun x =>
              (r (value p (proj N u) x, value p (proj N v) x, 0) * value p (proj N φ) x) * mode p j x :=
            continuous_iff_continuousAt.mpr fun x =>
              ((ContinuousAt.comp (g := r)
                (f := fun t => (value p (proj N u) t, value p (proj N v) t, (0 : ℝ)))
                (hr_cd _ (hmem_N x).1 _ (hmem_N x).2).continuousAt
                ((continuous_value hL _).continuousAt.prodMk
                  ((continuous_value hL _).continuousAt.prodMk continuousAt_const))).mul
                (continuous_value hL _).continuousAt).mul (continuous_mode p j).continuousAt
          exact hcont_N.aestronglyMeasurable
        · exact Eventually.of_forall fun N => ae_of_all _ fun x _ => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have h1 := abs_le.mp ((hval_bd (proj N u) x).trans
              ((mul_le_mul_of_nonneg_left (norm_proj_le N u) hC₁_nn).trans hC1_u.le))
            have h2 := abs_le.mp ((hval_bd (proj N v) x).trans
              ((mul_le_mul_of_nonneg_left (norm_proj_le N v) hC₁_nn).trans hC1_v.le))
            have h3 := (hval_bd (proj N φ) x).trans (mul_le_mul_of_nonneg_left (norm_proj_le N φ) hC₁_nn)
            exact mul_le_mul (mul_le_mul (hr0 _ h1 _ h2) h3 (abs_nonneg _) hM₀)
              (mode_abs_le p j x) (abs_nonneg _) (by positivity)
        · exact ae_of_all _ fun x _ => by
            have h1 := abs_le.mp ((hval_bd u x).trans hC1_u.le)
            have h2 := abs_le.mp ((hval_bd v x).trans hC1_v.le)
            exact (((hr_cd _ h1 _ h2).continuousAt.tendsto.comp
              ((hunif_u.tendsto_at x).prodMk_nhds ((hunif_v.tendsto_at x).prodMk_nhds tendsto_const_nhds))).mul
              (hunif_φ.tendsto_at x)).mul tendsto_const_nhds
      exact ((h_int.div_const p.L).const_mul (μ p j)).pow 2
    have hμ_sum : ∑ j ∈ Finset.range M,
        (μ p j * ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L)) ^ 2 ≤ K_w ^ 2 := by
      have ht_sum : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range M,
          (μ p j * ((∫ x in -(p.L / 2)..(p.L / 2),
            (r (value p (proj N u) x, value p (proj N v) x, 0) * value p (proj N φ) x) * mode p j x) / p.L)) ^ 2)
          atTop (𝓝 (∑ j ∈ Finset.range M,
            (μ p j * ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L)) ^ 2)) := by
        induction (Finset.range M) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]; exact (htend_j a).add ih
      exact le_of_tendsto ht_sum
        (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
            exact prod_finN_ibp_bound hL hu hv hφ hM₀ hM₁ hM₂ hC1_u hC1_v hr_cd hr0 hr1 hr2 M N hN)
    have hw_cont : ContinuousOn w (Icc (-(p.L / 2)) (p.L / 2)) := fun x _ =>
      ((ContinuousAt.comp (g := r) (f := fun t => (value p u t, value p v t, (0 : ℝ)))
        (hr_cd _ (abs_le.mp ((hval_bd u x).trans hC1_u.le)) _
          (abs_le.mp ((hval_bd v x).trans hC1_v.le))).continuousAt
        ((continuous_value hL u).continuousAt.prodMk
          ((continuous_value hL v).continuousAt.prodMk continuousAt_const))).mul
        (continuous_value hL φ).continuousAt).continuousWithinAt
    have hφ_L2 : (∫ x in -(p.L / 2)..(p.L / 2), (value p φ x) ^ 2) / p.L ≤ ‖φ‖ ^ 2 := by
      have heq : (∫ x in -(p.L / 2)..(p.L / 2), (value p φ x) ^ 2) / p.L =
          ∑' j : ℕ, coef p φ j * coef p φ j := by
        rw [tsum_coef_mul_eq_integral hL φ φ]
        congr 1; exact intervalIntegral.integral_congr fun _ _ => sq _
      have hsc : Summable fun j : ℕ => coef p φ j * coef p φ j :=
        (summable_sq φ).of_nonneg_of_le (fun _ => mul_self_nonneg _) fun j => by
          unfold coef; rw [← sq, div_pow, Real.sq_sqrt (q_pos p j).le]
          exact div_le_self (sq_nonneg _) (q_ge_one p j)
      rw [heq, norm_sq_eq_tsum]
      refine hsc.tsum_le_tsum (fun j => ?_) (summable_sq φ)
      unfold coef; rw [← sq, div_pow, Real.sq_sqrt (q_pos p j).le]
      exact div_le_self (sq_nonneg _) (q_ge_one p j)
    have h0_sum : ∑ j ∈ Finset.range M,
        ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L) ^ 2 ≤ (M₀ * ‖φ‖) ^ 2 := by
      refine (bessel_mode_le hL hw_cont M).trans ?_
      have hpt : (∫ x in -(p.L / 2)..(p.L / 2), (w x) ^ 2) / p.L ≤
          M₀ ^ 2 * ((∫ x in -(p.L / 2)..(p.L / 2), (value p φ x) ^ 2) / p.L) := by
        rw [show M₀ ^ 2 * ((∫ x in -(p.L / 2)..(p.L / 2), (value p φ x) ^ 2) / p.L) =
            (∫ x in -(p.L / 2)..(p.L / 2), M₀ ^ 2 * (value p φ x) ^ 2) / p.L by
          rw [intervalIntegral.integral_const_mul]; ring]
        exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (by linarith)
          ((hw_cont.pow 2).intervalIntegrable_of_Icc (by linarith))
          ((continuous_const.mul ((continuous_value hL φ).pow 2)).intervalIntegrable _ _) fun x _ => by
            dsimp only [w]; rw [mul_pow]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (hr0 _ (abs_le.mp ((hval_bd u x).trans hC1_u.le)) _
                (abs_le.mp ((hval_bd v x).trans hC1_v.le))) 2) hL.le
      exact hpt.trans ((mul_le_mul_of_nonneg_left hφ_L2 (sq_nonneg M₀)).trans_eq (by ring))
    have hpt_q : ∀ j, q p j * (analysis p w j) ^ 2 ≤
        2 * ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L) ^ 2 +
        2 * (μ p j * ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L)) ^ 2 := fun j => by
      have ha : q p j * (analysis p w j) ^ 2 =
          (q p j) ^ 2 * ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L) ^ 2 := by
        unfold analysis
        rw [div_pow, mul_pow, Real.sq_sqrt (q_pos p j).le, div_pow]; ring
      rw [ha]; unfold q
      nlinarith [sq_nonneg ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L),
        sq_nonneg (μ p j - 1)]
    calc ∑ j ∈ Finset.range M, q p j * (analysis p w j) ^ 2
        ≤ ∑ j ∈ Finset.range M, (2 * ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L) ^ 2 +
            2 * (μ p j * ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L)) ^ 2) :=
          Finset.sum_le_sum fun j _ => hpt_q j
      _ = 2 * ∑ j ∈ Finset.range M, ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L) ^ 2 +
          2 * ∑ j ∈ Finset.range M, (μ p j * ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L)) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (M₀ * ‖φ‖) ^ 2 + 2 * K_w ^ 2 := by linarith
  have hsumm : Summable (fun j : ℕ => q p j * (analysis p w j) ^ 2) :=
    summable_of_sum_range_le (fun j => mul_nonneg (q_pos p j).le (sq_nonneg _)) hsum_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hsum_le⟩

/-- `psi p n (buildChart fc n) r ∈ X²` with explicit rank-uniform bound. -/
theorem psi_mem_X2 {p : Model} (fc : FoldChartParams p) (n : ℕ) {r : Contact}
    {R M₀ M₁ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hv_V : ‖r.v‖ < fc.fb.V₀) (ha_A : |critical (buildChart fc n) r| < fc.fb.A₀)
    (hsp0 : speed p n (buildChart fc n) (critical (buildChart fc n) r) r.v = 0)
    (hlap_v : lap p r.v (r.V - slow p n (buildChart fc n) r.v))
    (hlap_φ : lap p (phi (buildChart fc n) r)
      (-fderiv ℝ (fun u' => F p n 0 u' r.v) (resting (buildChart fc n) r) (phi (buildChart fc n) r)))
    (hC1_u : Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) *
      ‖resting (buildChart fc n) r‖ < R)
    (hC1_v : Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖r.v‖ < R)
    (hr_cd : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R,
      ContDiffAt ℝ 2 (fun z => fderiv ℝ p.g z (1, 0, 0)) (z₁, z₂, 0))
    (hr0 : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R,
      |fderiv ℝ p.g (z₁, z₂, 0) (1, 0, 0)| ≤ M₀)
    (hr1 : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R,
      ‖fderiv ℝ (fun z => fderiv ℝ p.g z (1, 0, 0)) (z₁, z₂, 0)‖ ≤ M₁)
    (hr2 : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R,
      ‖fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ p.g z (1, 0, 0))) (z₁, z₂, 0)‖ ≤ M₂) :
    let g := buildChart fc n
    let u := resting g r
    let φ := phi g r
    let du := -F p n 0 u r.v
    let dv := r.V - slow p n g r.v
    let dφ := -fderiv ℝ (fun u' => F p n 0 u' r.v) u φ
    let C₁ : ℝ := Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)
    let K_w : ℝ := M₂ * (C₁ * (‖du‖ + ‖dv‖)) ^ 2 * (C₁ * ‖φ‖) +
      M₁ * (‖du‖ + ‖dv‖) * (C₁ * ‖φ‖) +
      2 * M₁ * (C₁ * (‖du‖ + ‖dv‖)) * (C₁ * ‖dφ‖) + M₀ * ‖dφ‖
    Summable (fun j : ℕ => q p j * (psi p n g r j) ^ 2) ∧
    (∑' j : ℕ, q p j * (psi p n g r j) ^ 2) ≤ 2 * (M₀ * ‖φ‖) ^ 2 + 2 * K_w ^ 2 := by
  intro g u φ du dv dφ C₁ K_w
  let hL := fc.fb.hL
  let gp := fc.fb.gp
  have ha_gp : |critical g r| < gp.A_g := lt_of_lt_of_le ha_A fc.fb.hA₀_le
  have hv_gp : ‖r.v‖ < gp.V_g := lt_of_lt_of_le hv_V fc.fb.hV₀_le
  have hv_R : ‖r.v‖ < gp.R_g := lt_of_lt_of_le hv_gp gp.hV_le_R
  have hinv := invariantAt_of_fluct_eq hL gp n g rfl ha_gp hv_gp
  have hlap_u : lap p u du := fun j => by
    have h := hinv.2.2.2.2.2 j
    have hsp0' : speed p n g (critical g r) r.v = 0 := hsp0
    change (speed p n g (critical g r) r.v • deriv (fun b => g.U b r.v) (critical g r) -
      F p n 0 (g.U (critical g r) r.v) r.v) j = -μ p j * (g.U (critical g r) r.v) j at h
    rw [hsp0', zero_smul, zero_sub] at h; exact h
  have hs_u : safe p 0 u r.v := safe_graphU hL gp n ha_gp hv_gp
  let r1 : Reaction := fun z => fderiv ℝ p.g z (1, 0, 0)
  let w : ℝ → ℝ := fun x => r1 (value p u x, value p r.v x, 0) * value p φ x
  obtain ⟨hsumm_w, hbd_w⟩ := prod_mem_X2_of_lap hL hlap_u hlap_v hlap_φ
    hM₀ hM₁ hM₂ hC1_u hC1_v hr_cd hr0 hr1 hr2
  have hpsi_eq : psi p n g r = proj n (Q (bundle (analysis p w))) := by
    have hU_d : DifferentiableAt ℝ (fun a => g.U a r.v) (critical g r) :=
      ((contDiffAt_graphU_five hL gp n (critical g r) hv_R).comp (critical g r)
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
    have hG_d : DifferentiableAt ℝ (fun u' => G p n 0 u' r.v) u :=
      ((contDiffAt_G hL n hs_u).comp u
        ((contDiffAt_const (c := (0 : ℝ))).prodMk
          (contDiffAt_id.prodMk (contDiffAt_const (c := r.v))))).differentiableAt (by simp)
    have hpsi_fd : psi p n g r = fderiv ℝ (fun u' => G p n 0 u' r.v) u φ := by
      change deriv ((fun u' => G p n 0 u' r.v) ∘ fun a => g.U a r.v) (critical g r) =
        fderiv ℝ (fun u' => G p n 0 u' r.v) u φ
      exact (hG_d.hasFDerivAt.comp_hasDerivAt (critical g r) hU_d.hasDerivAt).deriv
    rw [hpsi_fd, fderiv_G_u hL n hs_u]
    rfl
  have hle : ∀ j : ℕ, q p j * (psi p n g r j) ^ 2 ≤ q p j * (analysis p w j) ^ 2 := fun j => by
    rw [hpsi_eq, proj_apply]
    by_cases hm : n = 0 ∨ j < n
    · rw [ite_eq_left hm, Q_apply]
      by_cases hj : j = 0
      · subst hj; simp; exact mul_nonneg (q_pos p 0).le (sq_nonneg _)
      · rw [ite_eq_right hj]
        have hmem : Memℓp (analysis p w) 2 := by
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
          simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
          exact hsumm_w.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
            nlinarith [q_ge_one p k, sq_nonneg (analysis p w k)]
        rw [bundle_apply_of_mem hmem j]
    · rw [ite_eq_right hm]; simp; exact mul_nonneg (q_pos p j).le (sq_nonneg _)
  have hsumm : Summable (fun j : ℕ => q p j * (psi p n g r j) ^ 2) :=
    hsumm_w.of_nonneg_of_le (fun j => mul_nonneg (q_pos p j).le (sq_nonneg _)) hle
  exact ⟨hsumm, (hsumm.tsum_le_tsum hle hsumm_w).trans hbd_w⟩

end FoldExit.Incoming
