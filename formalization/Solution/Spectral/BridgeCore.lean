module

public import Solution.Spectral.Scale
public import Solution.Spectral.Algebra
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Spectral–Sobolev Equivalence Bridge (Core)

Exact Hilbert-space equivalence between the frozen spectral space `X` and
`H¹(-L/2, L/2)` for every `p : Model` with `0 < p.L`:
- `sinMode` basis, derivatives, boundary vanishing, and orthonormality
- `cosine_parseval` and `sine_parseval` via `tsum_sq_fourierCoeffOn`
- `valueCLM` (`sobolev_embed_continuous`)
- `analysis_value_eq` and `analysis_mul_eq_specMul`
- `analysis_ibp`, `reconCLM`, `weakDerivCLM`, `value_has_weak_deriv`,
  `parseval_H1`, `analysis_eq_reconCLM`, and `value_analysis_eq`
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ComplexConjugate
namespace FoldExit.Spectral

abbrev domK (p : Model) : Set ℝ := Icc (-(p.L / 2)) (p.L / 2)

lemma domK_nonempty (p : Model) (hL : 0 < p.L) : Nonempty (domK p) :=
  ⟨⟨0, by linarith, by linarith⟩⟩

instance domK_compact (p : Model) : CompactSpace (domK p) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- Mean-normalized sine eigenfunction on `[-L/2, L/2]`. -/
def sinMode (p : Model) (j : ℕ) (x : ℝ) : ℝ :=
  if j = 0 then 0 else Real.sqrt 2 * Real.sin (j * Real.pi * (x + p.L / 2) / p.L)

theorem sinMode_zero (p : Model) (x : ℝ) : sinMode p 0 x = 0 := by simp [sinMode]

theorem sinMode_abs_le (p : Model) (j : ℕ) (x : ℝ) : |sinMode p j x| ≤ Real.sqrt 2 := by
  unfold sinMode; split_ifs
  · simp
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

theorem sinMode_left_bdry {p : Model} (j : ℕ) : sinMode p j (-(p.L / 2)) = 0 := by
  unfold sinMode; split_ifs <;> simp

theorem sinMode_right_bdry {p : Model} (hL : 0 < p.L) (j : ℕ) : sinMode p j (p.L / 2) = 0 := by
  unfold sinMode; split_ifs with hj
  · rfl
  · have harg : (j : ℝ) * Real.pi * (p.L / 2 + p.L / 2) / p.L = (j : ℝ) * Real.pi := by
      field_simp [hL.ne']; ring
    rw [harg, Real.sin_nat_mul_pi, mul_zero]

theorem hasDerivAt_mode (p : Model) (j : ℕ) (x : ℝ) :
    HasDerivAt (mode p j) (-((j : ℝ) * Real.pi / p.L) * sinMode p j x) x := by
  unfold mode sinMode; split_ifs with hj
  · simp [hasDerivAt_const]
  · have hlin : HasDerivAt (fun y : ℝ => (j : ℝ) * Real.pi * (y + p.L / 2) / p.L)
        ((j : ℝ) * Real.pi / p.L) x :=
      ((((hasDerivAt_id x).add_const (p.L / 2)).const_mul ((j : ℝ) * Real.pi)).div_const p.L).congr_deriv
        (by ring)
    exact ((Real.hasDerivAt_cos _).comp x hlin |>.const_mul (Real.sqrt 2)).congr_deriv (by ring)

theorem hasDerivAt_sinMode (p : Model) (j : ℕ) (x : ℝ) :
    HasDerivAt (sinMode p j) (((j : ℝ) * Real.pi / p.L) * mode p j x) x := by
  unfold sinMode mode; split_ifs with hj
  · simp [hj, hasDerivAt_const]
  · have hlin : HasDerivAt (fun y : ℝ => (j : ℝ) * Real.pi * (y + p.L / 2) / p.L)
        ((j : ℝ) * Real.pi / p.L) x :=
      ((((hasDerivAt_id x).add_const (p.L / 2)).const_mul ((j : ℝ) * Real.pi)).div_const p.L).congr_deriv
        (by ring)
    exact ((Real.hasDerivAt_sin _).comp x hlin |>.const_mul (Real.sqrt 2)).congr_deriv (by ring)

theorem continuous_mode (p : Model) (j : ℕ) : Continuous (mode p j) := by
  unfold mode; split_ifs <;> fun_prop

theorem continuous_sinMode (p : Model) (j : ℕ) : Continuous (sinMode p j) := by
  unfold sinMode; split_ifs <;> fun_prop

theorem integral_cos_nat_mul_pi {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : k ≠ 0) :
    ∫ x in -(L / 2)..(L / 2), Real.cos ((k : ℝ) * Real.pi * (x + L / 2) / L) = 0 := by
  set c : ℝ := (k : ℝ) * Real.pi / L
  have hc : c ≠ 0 := by positivity
  have hd : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ => Real.sin ((k : ℝ) * Real.pi * (y + L / 2) / L) / c)
      (Real.cos ((k : ℝ) * Real.pi * (x + L / 2) / L)) x := fun x => by
    have hlin : HasDerivAt (fun y : ℝ => (k : ℝ) * Real.pi * (y + L / 2) / L) c x :=
      ((((hasDerivAt_id x).add_const (L / 2)).const_mul ((k : ℝ) * Real.pi)).div_const L).congr_deriv
        (by simp only [c]; ring)
    exact ((Real.hasDerivAt_sin _).comp x hlin |>.div_const c).congr_deriv (by field_simp [hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [show -(L / 2) + L / 2 = 0 by ring, show L / 2 + L / 2 = L by ring,
    show (k : ℝ) * Real.pi * L / L = (k : ℝ) * Real.pi by field_simp [hL.ne'],
    Real.sin_nat_mul_pi]; simp

private lemma cos_diff_nat {L : ℝ} (m n : ℕ) (x : ℝ) :
    Real.cos (((if m ≤ n then n - m else m - n : ℕ) : ℝ) * Real.pi * (x + L / 2) / L) =
      Real.cos ((m : ℝ) * Real.pi * (x + L / 2) / L - (n : ℝ) * Real.pi * (x + L / 2) / L) := by
  split_ifs with hle
  · rw [Nat.cast_sub hle, ← Real.cos_neg]; congr 1; ring
  · push Not at hle; rw [Nat.cast_sub hle.le]; congr 1; ring

theorem integral_mode_mul_mode {p : Model} (hL : 0 < p.L) (m n : ℕ) :
    (∫ x in -(p.L / 2)..(p.L / 2), mode p m x * mode p n x) / p.L = if m = n then 1 else 0 := by
  have hconst : (∫ _x in -(p.L / 2)..(p.L / 2), (1 : ℝ)) / p.L = 1 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, show p.L / 2 - -(p.L / 2) = p.L by ring,
      div_self hL.ne']
  by_cases hm : m = 0 <;> by_cases hn : n = 0
  · subst hm; subst hn; simpa [mode] using hconst
  · subst hm
    simp only [mode, ↓reduceIte, hn, one_mul, Ne.symm hn]
    rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul_pi hL hn, mul_zero, zero_div]
  · subst hn
    simp only [mode, ↓reduceIte, hm, mul_one]
    rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul_pi hL hm, mul_zero, zero_div]
  · have h_eq : ∀ x, mode p m x * mode p n x =
        Real.cos (((m + n : ℕ) : ℝ) * Real.pi * (x + p.L / 2) / p.L) +
        Real.cos (((if m ≤ n then n - m else m - n : ℕ) : ℝ) * Real.pi * (x + p.L / 2) / p.L) := by
      intro x
      simp only [mode, hm, hn, ↓reduceIte]
      have harg1 : ((m + n : ℕ) : ℝ) * Real.pi * (x + p.L / 2) / p.L =
          (m : ℝ) * Real.pi * (x + p.L / 2) / p.L + (n : ℝ) * Real.pi * (x + p.L / 2) / p.L := by
        push_cast; ring
      rw [harg1, cos_diff_nat m n x, Real.cos_add, Real.cos_sub]
      have hmul : ∀ a b : ℝ, Real.sqrt 2 * a * (Real.sqrt 2 * b) = 2 * (a * b) := fun a b => by
        calc _ = (Real.sqrt 2 * Real.sqrt 2) * (a * b) := by ring
          _ = 2 * (a * b) := by rw [Real.mul_self_sqrt (by norm_num)]
      rw [hmul]; ring
    simp_rw [h_eq]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_cos_nat_mul_pi hL (by omega : m + n ≠ 0), zero_add]
    by_cases hmn : m = n
    · subst hmn; simpa using hconst
    · simp only [hmn, ↓reduceIte]
      rw [integral_cos_nat_mul_pi hL (by split_ifs <;> omega), zero_div]

theorem integral_sinMode_mul_sinMode {p : Model} (hL : 0 < p.L) (m n : ℕ) :
    (∫ x in -(p.L / 2)..(p.L / 2), sinMode p m x * sinMode p n x) / p.L =
      if m = 0 ∨ n = 0 then 0 else if m = n then 1 else 0 := by
  have hconst : (∫ _x in -(p.L / 2)..(p.L / 2), (1 : ℝ)) / p.L = 1 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, show p.L / 2 - -(p.L / 2) = p.L by ring,
      div_self hL.ne']
  by_cases hm : m = 0
  · subst hm; simp [sinMode]
  by_cases hn : n = 0
  · subst hn; simp [sinMode, hm]
  simp only [hm, hn, or_self, ↓reduceIte]
  have h_eq : ∀ x, sinMode p m x * sinMode p n x =
      Real.cos (((if m ≤ n then n - m else m - n : ℕ) : ℝ) * Real.pi * (x + p.L / 2) / p.L) -
      Real.cos (((m + n : ℕ) : ℝ) * Real.pi * (x + p.L / 2) / p.L) := by
    intro x
    simp only [sinMode, hm, hn, ↓reduceIte]
    have harg1 : ((m + n : ℕ) : ℝ) * Real.pi * (x + p.L / 2) / p.L =
        (m : ℝ) * Real.pi * (x + p.L / 2) / p.L + (n : ℝ) * Real.pi * (x + p.L / 2) / p.L := by
      push_cast; ring
    rw [harg1, cos_diff_nat m n x, Real.cos_add, Real.cos_sub]
    have hmul : ∀ a b : ℝ, Real.sqrt 2 * a * (Real.sqrt 2 * b) = 2 * (a * b) := fun a b => by
      calc _ = (Real.sqrt 2 * Real.sqrt 2) * (a * b) := by ring
        _ = 2 * (a * b) := by rw [Real.mul_self_sqrt (by norm_num)]
    rw [hmul]; ring
  simp_rw [h_eq]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_nat_mul_pi hL (by omega : m + n ≠ 0), sub_zero]
  by_cases hmn : m = n
  · subst hmn; simpa using hconst
  · simp only [hmn, ↓reduceIte]
    rw [integral_cos_nat_mul_pi hL (by split_ifs <;> omega), zero_div]

/-! ### Even/odd extensions and Parseval on `[-L/2, L/2]` -/

/-- Even `2L`-periodic extension of a function on `[-L/2, L/2]` shifted to `[0, 2L]`. -/
def wEven (p : Model) (w : ℝ → ℝ) (y : ℝ) : ℂ :=
  if y ≤ p.L then (w (y - p.L / 2) : ℂ) else (w (3 * p.L / 2 - y) : ℂ)

/-- Odd `2L`-periodic extension of a function on `[-L/2, L/2]` shifted to `[0, 2L]`. -/
def gOdd (p : Model) (g : ℝ → ℝ) (y : ℝ) : ℂ :=
  if y ≤ p.L then (g (y - p.L / 2) : ℂ) else -(g (3 * p.L / 2 - y) : ℂ)

private lemma fourier_val_eq_exp {T : ℝ} (hT : 0 < T) (k : ℤ) (y : ℝ) :
    fourier (T := T) k (y : AddCircle T) = Complex.exp (2 * Real.pi * Complex.I * k * y / T) := by
  haveI : Fact (0 < T) := ⟨hT⟩
  rw [fourier_coe_apply]

private lemma fourier_neg_refl {T : ℝ} (hT : 0 < T) (k : ℤ) (y : ℝ) :
    fourier (T := T) (-k) ((T - y : ℝ) : AddCircle T) = fourier (T := T) k (y : AddCircle T) := by
  rw [fourier_val_eq_exp hT, fourier_val_eq_exp hT]
  have hexp : 2 * Real.pi * Complex.I * ↑(-k) * ↑(T - y) / ↑T =
      2 * Real.pi * Complex.I * ↑k * ↑y / ↑T + (↑(-k) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hT.ne']; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma fourier_add_refl {T : ℝ} (hT : 0 < T) (k : ℤ) (y : ℝ) :
    fourier (T := T) (-k) (y : AddCircle T) + fourier (T := T) k (y : AddCircle T) =
      (2 * Real.cos (2 * Real.pi * (k : ℝ) * y / T) : ℝ) := by
  rw [fourier_val_eq_exp hT, fourier_val_eq_exp hT]
  set θ : ℝ := 2 * Real.pi * (k : ℝ) * y / T
  have h1 : 2 * Real.pi * Complex.I * ↑(-k) * ↑y / ↑T = ((-θ : ℝ) : ℂ) * Complex.I := by
    simp only [θ]; push_cast; ring
  have h2 : 2 * Real.pi * Complex.I * ↑k * ↑y / ↑T = (θ : ℂ) * Complex.I := by
    simp only [θ]; push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma fourier_sub_refl {T : ℝ} (hT : 0 < T) (k : ℤ) (y : ℝ) :
    fourier (T := T) (-k) (y : AddCircle T) - fourier (T := T) k (y : AddCircle T) =
      -2 * Complex.I * (Real.sin (2 * Real.pi * (k : ℝ) * y / T) : ℝ) := by
  rw [fourier_val_eq_exp hT, fourier_val_eq_exp hT]
  set θ : ℝ := 2 * Real.pi * (k : ℝ) * y / T
  have h1 : 2 * Real.pi * Complex.I * ↑(-k) * ↑y / ↑T = ((-θ : ℝ) : ℂ) * Complex.I := by
    simp only [θ]; push_cast; ring
  have h2 : 2 * Real.pi * Complex.I * ↑k * ↑y / ↑T = (θ : ℂ) * Complex.I := by
    simp only [θ]; push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma memLp_even_odd {p : Model} (hL : 0 < p.L) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2)))) :
    MemLp (wEven p f) 2 (volume.restrict (Ioc 0 (2 * p.L))) ∧
    MemLp (gOdd p f) 2 (volume.restrict (Ioc 0 (2 * p.L))) := by
  have hL_mp1 : MeasurePreserving (fun y : ℝ => y - p.L / 2)
      (volume.restrict (Ioc 0 p.L)) (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))) := by
    have hpre : (fun y : ℝ => y - p.L / 2) ⁻¹' Ioc (-(p.L / 2)) (p.L / 2) = Ioc 0 p.L := by
      ext y; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← hpre]
    exact (measurePreserving_sub_right volume (p.L / 2)).restrict_preimage_emb
      (measurableEmbedding_subRight _) _
  have hL_mp2 : MeasurePreserving (fun y : ℝ => 3 * p.L / 2 - y)
      (volume.restrict (Ioc p.L (2 * p.L))) (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
    have hpre : ((fun x : ℝ => 3 * p.L / 2 + x) ∘ Neg.neg) ⁻¹' Ioc (-(p.L / 2)) (p.L / 2) =
        Ico p.L (2 * p.L) := by
      ext y; simp only [mem_preimage, Function.comp_apply, mem_Ioc, mem_Ico]
      constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    have hmp0 := (measurePreserving_add_left volume (3 * p.L / 2)).comp (Measure.measurePreserving_neg volume)
    have hmp1 := hmp0.restrict_preimage_emb ((measurableEmbedding_addLeft _).comp measurableEmbedding_neg)
      (Ioc (-(p.L / 2)) (p.L / 2))
    rw [hpre] at hmp1
    refine ⟨(by fun_prop : Measurable fun y : ℝ => 3 * p.L / 2 - y), ?_⟩
    convert hmp1.map_eq using 2; funext y; simp only [Function.comp_apply]; ring
  have h1 : MemLp (fun y : ℝ => (f (y - p.L / 2) : ℂ)) 2 (volume.restrict (Ioc 0 p.L)) :=
    (hf.comp_measurePreserving hL_mp1).ofReal
  have h2 : MemLp (fun y : ℝ => (f (3 * p.L / 2 - y) : ℂ)) 2 (volume.restrict (Ioc p.L (2 * p.L))) :=
    (hf.comp_measurePreserving hL_mp2).ofReal
  have hind1 : MemLp ((Ioc 0 p.L).indicator fun y : ℝ => (f (y - p.L / 2) : ℂ)) 2
      (volume.restrict (Ioc 0 (2 * p.L))) :=
    ((memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr h1).restrict _
  have hind2 : MemLp ((Ioc p.L (2 * p.L)).indicator fun y : ℝ => (f (3 * p.L / 2 - y) : ℂ)) 2
      (volume.restrict (Ioc 0 (2 * p.L))) :=
    ((memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr h2).restrict _
  constructor
  · refine (hind1.add hind2).ae_eq ((ae_restrict_mem measurableSet_Ioc).mono fun y hy => ?_)
    simp only [Pi.add_apply, wEven]
    by_cases hle : y ≤ p.L
    · rw [ite_eq_left hle, Set.indicator_of_mem (⟨hy.1, hle⟩ : y ∈ Ioc 0 p.L),
        Set.indicator_of_notMem (fun (h : y ∈ Ioc p.L (2 * p.L)) => by linarith [h.1]), add_zero]
    · push Not at hle
      rw [ite_eq_right (not_le.mpr hle),
        Set.indicator_of_notMem (fun (h : y ∈ Ioc 0 p.L) => by linarith [h.2]),
        Set.indicator_of_mem (⟨hle, hy.2⟩ : y ∈ Ioc p.L (2 * p.L)), zero_add]
  · refine (hind1.sub hind2).ae_eq ((ae_restrict_mem measurableSet_Ioc).mono fun y hy => ?_)
    simp only [Pi.sub_apply, gOdd]
    by_cases hle : y ≤ p.L
    · rw [ite_eq_left hle, Set.indicator_of_mem (⟨hy.1, hle⟩ : y ∈ Ioc 0 p.L),
        Set.indicator_of_notMem (fun (h : y ∈ Ioc p.L (2 * p.L)) => by linarith [h.1]), sub_zero]
    · push Not at hle
      rw [ite_eq_right (not_le.mpr hle),
        Set.indicator_of_notMem (fun (h : y ∈ Ioc 0 p.L) => by linarith [h.2]),
        Set.indicator_of_mem (⟨hle, hy.2⟩ : y ∈ Ioc p.L (2 * p.L)), zero_sub]

private lemma intervalIntegrable_ofReal_comp {a b : ℝ} {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume a b) :
    IntervalIntegrable (fun x : ℝ => (w x : ℂ)) volume a b := by
  exact ⟨Complex.ofRealCLM.integrable_comp hw.1, Complex.ofRealCLM.integrable_comp hw.2⟩

private lemma intervalIntegrable_mul_fourier {p : Model} (hL : 0 < p.L) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume (-(p.L / 2)) (p.L / 2)) (k : ℤ) :
    IntervalIntegrable (fun y : ℝ => fourier (T := 2 * p.L) k (y : AddCircle (2 * p.L)) *
      (w (y - p.L / 2) : ℂ)) volume 0 p.L := by
  haveI : Fact (0 < 2 * p.L) := ⟨by linarith⟩
  have h1 := intervalIntegrable_ofReal_comp (hw.comp_sub_right (p.L / 2))
  rw [show -(p.L / 2) + p.L / 2 = 0 by ring, show p.L / 2 + p.L / 2 = p.L by ring] at h1
  exact h1.continuousOn_mul ((fourier k).continuous.comp continuous_quotient_mk' |>.continuousOn)

private lemma intervalIntegrable_refl_mul_fourier {p : Model} (hL : 0 < p.L) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume (-(p.L / 2)) (p.L / 2)) (k : ℤ) :
    IntervalIntegrable (fun y : ℝ => fourier (T := 2 * p.L) k (y : AddCircle (2 * p.L)) *
      (w (3 * p.L / 2 - y) : ℂ)) volume p.L (2 * p.L) := by
  haveI : Fact (0 < 2 * p.L) := ⟨by linarith⟩
  have h1 := intervalIntegrable_ofReal_comp (hw.comp_sub_left (3 * p.L / 2)).symm
  rw [show 3 * p.L / 2 - p.L / 2 = p.L by ring, show 3 * p.L / 2 - -(p.L / 2) = 2 * p.L by ring] at h1
  exact h1.continuousOn_mul ((fourier k).continuous.comp continuous_quotient_mk' |>.continuousOn)

private lemma fourierCoeffOn_wEven {p : Model} (hL : 0 < p.L) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume (-(p.L / 2)) (p.L / 2)) (k : ℤ) :
    fourierCoeffOn (by linarith : (0 : ℝ) < 2 * p.L) (wEven p w) k =
      ((if k = 0 then (∫ x in -(p.L / 2)..(p.L / 2), w x) / p.L
        else (∫ x in -(p.L / 2)..(p.L / 2), w x * mode p k.natAbs x) / (Real.sqrt 2 * p.L)) : ℝ) := by
  have hT : (0 : ℝ) < 2 * p.L := by linarith
  have hI1 := intervalIntegrable_mul_fourier hL hw (-k)
  have hI1' := intervalIntegrable_mul_fourier hL hw k
  have hI2 := intervalIntegrable_refl_mul_fourier hL hw (-k)
  rw [fourierCoeffOn_eq_integral]
  rw [sub_zero, one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp_rw [smul_eq_mul]
  have hsplit : ∫ y in (0 : ℝ)..(2 * p.L), fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * wEven p w y =
      (∫ y in (0 : ℝ)..p.L, fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * (w (y - p.L / 2) : ℂ)) +
      (∫ y in p.L..(2 * p.L), fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * (w (3 * p.L / 2 - y) : ℂ)) := by
    have h1 : IntervalIntegrable (fun y : ℝ => fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * wEven p w y)
        volume 0 p.L := hI1.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun y hy => by
      rw [uIoc_of_le hL.le] at hy; simp only [wEven, ite_eq_left hy.2])
    have h2 : IntervalIntegrable (fun y : ℝ => fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * wEven p w y)
        volume p.L (2 * p.L) := hI2.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun y hy => by
      rw [uIoc_of_le (by linarith)] at hy; simp only [wEven, ite_eq_right (not_le.mpr hy.1)])
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    congr 1
    · exact intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => by
        rw [uIoc_of_le hL.le] at hy; simp only [wEven, ite_eq_left hy.2])
    · exact intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => by
        rw [uIoc_of_le (by linarith)] at hy; simp only [wEven, ite_eq_right (not_le.mpr hy.1)])
  rw [hsplit]
  have hsub2 : ∫ y in p.L..(2 * p.L), fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * (w (3 * p.L / 2 - y) : ℂ) =
      ∫ y in (0 : ℝ)..p.L, fourier (T := 2 * p.L) k (y : AddCircle (2 * p.L)) * (w (y - p.L / 2) : ℂ) := by
    have h := intervalIntegral.integral_comp_sub_left (fun y : ℝ =>
      fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * (w (3 * p.L / 2 - y) : ℂ)) (2 * p.L)
      (a := 0) (b := p.L)
    rw [show 2 * p.L - p.L = p.L by ring, show 2 * p.L - 0 = 2 * p.L by ring] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun y _ => by
      rw [fourier_neg_refl hT k y, show 3 * p.L / 2 - (2 * p.L - y) = y - p.L / 2 by ring]
  rw [hsub2, ← intervalIntegral.integral_add hI1 hI1']
  have hcomb : ∀ y : ℝ,
      fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * (w (y - p.L / 2) : ℂ) +
      fourier (T := 2 * p.L) k (y : AddCircle (2 * p.L)) * (w (y - p.L / 2) : ℂ) =
      ((2 * (w (y - p.L / 2) * Real.cos ((k.natAbs : ℝ) * Real.pi * y / p.L)) : ℝ) : ℂ) := by
    intro y; rw [← add_mul, fourier_add_refl hT k y]
    have harg : 2 * Real.pi * (k : ℝ) * y / (2 * p.L) = (k : ℝ) * Real.pi * y / p.L := by
      field_simp [hL.ne']
    have hcos : Real.cos ((k : ℝ) * Real.pi * y / p.L) = Real.cos ((k.natAbs : ℝ) * Real.pi * y / p.L) := by
      rcases Int.natAbs_eq k with hk | hk
      · conv_lhs => rw [hk]
        rw [Int.cast_natCast]
      · conv_lhs => rw [hk]
        rw [Int.cast_neg, Int.cast_natCast,
          show -((k.natAbs : ℝ)) * Real.pi * y / p.L = -((k.natAbs : ℝ) * Real.pi * y / p.L) by ring,
          Real.cos_neg]
    rw [harg, hcos]; push_cast; ring
  simp_rw [hcomb]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun x : ℝ => w x * Real.cos ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L)) (p.L / 2)
    (a := 0) (b := p.L)
  simp only [sub_add_cancel, show (0 : ℝ) - p.L / 2 = -(p.L / 2) by ring,
    show p.L - p.L / 2 = p.L / 2 by ring] at hshift
  rw [hshift]
  have htwo : ((2 * p.L : ℝ) : ℂ)⁻¹ * ((2 * ∫ x in -(p.L / 2)..(p.L / 2),
      w x * Real.cos ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L) : ℝ) : ℂ) =
      (((∫ x in -(p.L / 2)..(p.L / 2),
        w x * Real.cos ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L)) / p.L : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1
    have hL' : p.L ≠ 0 := hL.ne'
    calc (2 * p.L)⁻¹ * (2 * ∫ x in -(p.L / 2)..(p.L / 2),
            w x * Real.cos ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L))
        = (2⁻¹ * 2) * ((∫ x in -(p.L / 2)..(p.L / 2),
            w x * Real.cos ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L)) / p.L) := by
          rw [mul_inv]; ring
      _ = _ := by norm_num
  rw [show (2 * (p.L : ℂ))⁻¹ * ((2 * ∫ x in -(p.L / 2)..(p.L / 2),
      w x * Real.cos ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L) : ℝ) : ℂ) =
      ((2 * p.L : ℝ) : ℂ)⁻¹ * ((2 * ∫ x in -(p.L / 2)..(p.L / 2),
      w x * Real.cos ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L) : ℝ) : ℂ) by push_cast; rfl,
    htwo]
  congr 1
  split_ifs with hk
  · subst hk; simp
  · have hna : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
    simp only [mode, hna, ↓reduceIte]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [show (fun x => w x * (Real.sqrt 2 * Real.cos ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L))) =
        (fun x => Real.sqrt 2 * (w x * Real.cos ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L))) by funext; ring,
      intervalIntegral.integral_const_mul, mul_div_mul_left _ _ hs2]

private lemma fourierCoeffOn_gOdd {p : Model} (hL : 0 < p.L) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-(p.L / 2)) (p.L / 2)) (k : ℤ) :
    fourierCoeffOn (by linarith : (0 : ℝ) < 2 * p.L) (gOdd p g) k =
      -Complex.I * ((if k = 0 then (0 : ℝ)
        else ((k.sign : ℝ) * (∫ x in -(p.L / 2)..(p.L / 2), g x * sinMode p k.natAbs x) /
          (Real.sqrt 2 * p.L))) : ℝ) := by
  have hT : (0 : ℝ) < 2 * p.L := by linarith
  have hI1 := intervalIntegrable_mul_fourier hL hg (-k)
  have hI1' := intervalIntegrable_mul_fourier hL hg k
  have hI2 := (intervalIntegrable_refl_mul_fourier hL hg (-k)).neg
  rw [fourierCoeffOn_eq_integral]
  rw [sub_zero, one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp_rw [smul_eq_mul]
  have hsplit : ∫ y in (0 : ℝ)..(2 * p.L), fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * gOdd p g y =
      (∫ y in (0 : ℝ)..p.L, fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * (g (y - p.L / 2) : ℂ)) -
      (∫ y in p.L..(2 * p.L), fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * (g (3 * p.L / 2 - y) : ℂ)) := by
    have h1 : IntervalIntegrable (fun y : ℝ => fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * gOdd p g y)
        volume 0 p.L := hI1.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun y hy => by
      rw [uIoc_of_le hL.le] at hy; simp only [gOdd, ite_eq_left hy.2])
    have h2 : IntervalIntegrable (fun y : ℝ => fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * gOdd p g y)
        volume p.L (2 * p.L) := hI2.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun y hy => by
      rw [uIoc_of_le (by linarith)] at hy; simp only [gOdd, ite_eq_right (not_le.mpr hy.1), mul_neg, Pi.neg_apply])
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, sub_eq_add_neg]
    congr 1
    · exact intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => by
        rw [uIoc_of_le hL.le] at hy; simp only [gOdd, ite_eq_left hy.2])
    · rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => by
        rw [uIoc_of_le (by linarith)] at hy; simp only [gOdd, ite_eq_right (not_le.mpr hy.1), mul_neg])
  rw [hsplit]
  have hsub2 : ∫ y in p.L..(2 * p.L), fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * (g (3 * p.L / 2 - y) : ℂ) =
      ∫ y in (0 : ℝ)..p.L, fourier (T := 2 * p.L) k (y : AddCircle (2 * p.L)) * (g (y - p.L / 2) : ℂ) := by
    have h := intervalIntegral.integral_comp_sub_left (fun y : ℝ =>
      fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * (g (3 * p.L / 2 - y) : ℂ)) (2 * p.L)
      (a := 0) (b := p.L)
    rw [show 2 * p.L - p.L = p.L by ring, show 2 * p.L - 0 = 2 * p.L by ring] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun y _ => by
      rw [fourier_neg_refl hT k y, show 3 * p.L / 2 - (2 * p.L - y) = y - p.L / 2 by ring]
  rw [hsub2, ← intervalIntegral.integral_sub hI1 hI1']
  have hcomb : ∀ y : ℝ,
      fourier (T := 2 * p.L) (-k) (y : AddCircle (2 * p.L)) * (g (y - p.L / 2) : ℂ) -
      fourier (T := 2 * p.L) k (y : AddCircle (2 * p.L)) * (g (y - p.L / 2) : ℂ) =
      (-2 * Complex.I) * (((k.sign : ℝ) * (g (y - p.L / 2) * Real.sin ((k.natAbs : ℝ) * Real.pi * y / p.L)) : ℝ) : ℂ) := by
    intro y; rw [← sub_mul, fourier_sub_refl hT k y]
    have harg : 2 * Real.pi * (k : ℝ) * y / (2 * p.L) = (k : ℝ) * Real.pi * y / p.L := by
      field_simp [hL.ne']
    have hsin : Real.sin ((k : ℝ) * Real.pi * y / p.L) =
        (k.sign : ℝ) * Real.sin ((k.natAbs : ℝ) * Real.pi * y / p.L) := by
      rcases lt_trichotomy k 0 with hneg | rfl | hpos
      · rw [Int.sign_eq_neg_one_of_neg hneg, show (k : ℝ) = -(k.natAbs : ℝ) by
          have := Int.ofNat_natAbs_of_nonpos hneg.le; exact_mod_cast (by linarith : k = -(k.natAbs : ℤ))]
        rw [show -((k.natAbs : ℝ)) * Real.pi * y / p.L = -((k.natAbs : ℝ) * Real.pi * y / p.L) by ring,
          Real.sin_neg]; norm_num
      · simp
      · rw [Int.sign_eq_one_of_pos hpos, show (k : ℝ) = (k.natAbs : ℝ) by
          have : k = (k.natAbs : ℤ) := (Int.natAbs_of_nonneg hpos.le).symm
          conv_lhs => rw [this]
          exact Int.cast_natCast _]; norm_num
    rw [harg, hsin]; push_cast; ring
  simp_rw [hcomb]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun x : ℝ => g x * Real.sin ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L)) (p.L / 2)
    (a := 0) (b := p.L)
  simp only [sub_add_cancel, show (0 : ℝ) - p.L / 2 = -(p.L / 2) by ring,
    show p.L - p.L / 2 = p.L / 2 by ring] at hshift
  rw [hshift]
  have htwo : ((2 * p.L : ℝ) : ℂ)⁻¹ * (-2 * Complex.I * (((k.sign : ℝ) * ∫ x in -(p.L / 2)..(p.L / 2),
      g x * Real.sin ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L) : ℝ) : ℂ)) =
      -Complex.I * ((((k.sign : ℝ) * ∫ x in -(p.L / 2)..(p.L / 2),
        g x * Real.sin ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L)) / p.L : ℝ) : ℂ) := by
    set J : ℝ := (k.sign : ℝ) * ∫ x in -(p.L / 2)..(p.L / 2),
      g x * Real.sin ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L)
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div]
    have hL' : (p.L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp [hL']
  rw [show (2 * (p.L : ℂ))⁻¹ * (-2 * Complex.I * (((k.sign : ℝ) * ∫ x in -(p.L / 2)..(p.L / 2),
      g x * Real.sin ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L) : ℝ) : ℂ)) =
      ((2 * p.L : ℝ) : ℂ)⁻¹ * (-2 * Complex.I * (((k.sign : ℝ) * ∫ x in -(p.L / 2)..(p.L / 2),
      g x * Real.sin ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L) : ℝ) : ℂ)) by push_cast; rfl,
    htwo]
  congr 2
  split_ifs with hk
  · subst hk; simp
  · have hna : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
    simp only [sinMode, hna, ↓reduceIte]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [show (fun x => g x * (Real.sqrt 2 * Real.sin ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L))) =
        (fun x => Real.sqrt 2 * (g x * Real.sin ((k.natAbs : ℝ) * Real.pi * (x + p.L / 2) / p.L))) by funext; ring,
      intervalIntegral.integral_const_mul, mul_left_comm (k.sign : ℝ), mul_div_mul_left _ _ hs2]

private lemma tsum_int_pair {f : ℕ → ℝ} (hf : Summable f) :
    ∑' k : ℤ, (if k = 0 then f 0 else f k.natAbs / 2) = ∑' j : ℕ, f j := by
  have hpos : Summable fun n : ℕ => f (n + 1) / 2 := (summable_nat_add_iff 1).mpr (hf.div_const 2)
  have hsum_int : Summable (fun k : ℤ => if k = 0 then f 0 else f k.natAbs / 2) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨(summable_nat_add_iff 1).mp (hpos.congr fun n => ?_),
      (summable_nat_add_iff 1).mp (hpos.congr fun n => ?_)⟩
    · rw [ite_eq_right (by omega : ((n + 1 : ℕ) : ℤ) ≠ 0), Int.natAbs_natCast]
    · rw [ite_eq_right (by omega : -((n + 1 : ℕ) : ℤ) ≠ 0), Int.natAbs_neg, Int.natAbs_natCast]
  rw [tsum_int_eq_zero_add_tsum_pnat hsum_int]
  simp only [↓reduceIte, PNat.ne_zero, Int.natCast_eq_zero, neg_eq_zero, Int.natAbs_natCast, Int.natAbs_neg]
  have hp_sum : Summable fun n : ℕ+ => f n.val / 2 :=
    (hpos.comp_injective Equiv.pnatEquivNat.injective).congr fun n => by
      simp [Equiv.pnatEquivNat, Nat.sub_add_cancel n.pos]
  have h2 : ∑' n : ℕ+, f n.val = ∑' n : ℕ, f (n + 1) :=
    (Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ => f n.val)).symm
  rw [add_assoc, ← hp_sum.tsum_add hp_sum,
    show (∑' n : ℕ+, (f n.val / 2 + f n.val / 2)) = ∑' n : ℕ+, f n.val from
      tsum_congr fun n => by ring,
    h2, ← hf.tsum_eq_zero_add]

private lemma integral_sq_even_odd {p : Model} (hL : 0 < p.L) {w : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2)))) :
    (2 * p.L)⁻¹ * (∫ y in (0 : ℝ)..(2 * p.L), ‖wEven p w y‖ ^ 2) =
      (∫ x in -(p.L / 2)..(p.L / 2), (w x) ^ 2) / p.L ∧
    (2 * p.L)⁻¹ * (∫ y in (0 : ℝ)..(2 * p.L), ‖gOdd p w y‖ ^ 2) =
      (∫ x in -(p.L / 2)..(p.L / 2), (w x) ^ 2) / p.L := by
  have hsq_int : IntervalIntegrable (fun x => (w x) ^ 2) volume (-(p.L / 2)) (p.L / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]; exact hw.integrable_sq
  have hsq1 : IntervalIntegrable (fun y : ℝ => (w (y - p.L / 2)) ^ 2) volume 0 p.L := by
    have := hsq_int.comp_sub_right (p.L / 2)
    rwa [show -(p.L / 2) + p.L / 2 = 0 by ring, show p.L / 2 + p.L / 2 = p.L by ring] at this
  have hsq2 : IntervalIntegrable (fun y : ℝ => (w (3 * p.L / 2 - y)) ^ 2) volume p.L (2 * p.L) := by
    have := (hsq_int.comp_sub_left (3 * p.L / 2)).symm
    rwa [show 3 * p.L / 2 - p.L / 2 = p.L by ring, show 3 * p.L / 2 - -(p.L / 2) = 2 * p.L by ring] at this
  have hs1 : ∫ y in (0 : ℝ)..p.L, (w (y - p.L / 2)) ^ 2 = ∫ x in -(p.L / 2)..(p.L / 2), (w x) ^ 2 := by
    have := intervalIntegral.integral_comp_sub_right (fun x => (w x) ^ 2) (p.L / 2) (a := 0) (b := p.L)
    simpa [show (0 : ℝ) - p.L / 2 = -(p.L / 2) by ring, show p.L - p.L / 2 = p.L / 2 by ring] using this
  have hs2 : ∫ y in p.L..(2 * p.L), (w (3 * p.L / 2 - y)) ^ 2 = ∫ x in -(p.L / 2)..(p.L / 2), (w x) ^ 2 := by
    have := intervalIntegral.integral_comp_sub_left (fun x => (w x) ^ 2) (3 * p.L / 2)
      (a := p.L) (b := 2 * p.L)
    rwa [show 3 * p.L / 2 - 2 * p.L = -(p.L / 2) by ring, show 3 * p.L / 2 - p.L = p.L / 2 by ring] at this
  constructor
  · have h1 : IntervalIntegrable (fun y : ℝ => ‖wEven p w y‖ ^ 2) volume 0 p.L :=
      hsq1.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun y hy => by
        rw [uIoc_of_le hL.le] at hy; simp [wEven, hy.2, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have h2 : IntervalIntegrable (fun y : ℝ => ‖wEven p w y‖ ^ 2) volume p.L (2 * p.L) :=
      hsq2.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun y hy => by
        rw [uIoc_of_le (by linarith)] at hy; simp [wEven, not_le.mpr hy.1, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hi1 : ∫ y in (0 : ℝ)..p.L, ‖wEven p w y‖ ^ 2 = ∫ x in -(p.L / 2)..(p.L / 2), (w x) ^ 2 := by
      rw [← hs1]; exact intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => by
        rw [uIoc_of_le hL.le] at hy; simp [wEven, hy.2, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hi2 : ∫ y in p.L..(2 * p.L), ‖wEven p w y‖ ^ 2 = ∫ x in -(p.L / 2)..(p.L / 2), (w x) ^ 2 := by
      rw [← hs2]; exact intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => by
        rw [uIoc_of_le (by linarith)] at hy; simp [wEven, not_le.mpr hy.1, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hi1, hi2]
    field_simp [hL.ne']; ring
  · have h1 : IntervalIntegrable (fun y : ℝ => ‖gOdd p w y‖ ^ 2) volume 0 p.L :=
      hsq1.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun y hy => by
        rw [uIoc_of_le hL.le] at hy; simp [gOdd, hy.2, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have h2 : IntervalIntegrable (fun y : ℝ => ‖gOdd p w y‖ ^ 2) volume p.L (2 * p.L) :=
      hsq2.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun y hy => by
        rw [uIoc_of_le (by linarith)] at hy; simp [gOdd, not_le.mpr hy.1, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hi1 : ∫ y in (0 : ℝ)..p.L, ‖gOdd p w y‖ ^ 2 = ∫ x in -(p.L / 2)..(p.L / 2), (w x) ^ 2 := by
      rw [← hs1]; exact intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => by
        rw [uIoc_of_le hL.le] at hy; simp [gOdd, hy.2, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hi2 : ∫ y in p.L..(2 * p.L), ‖gOdd p w y‖ ^ 2 = ∫ x in -(p.L / 2)..(p.L / 2), (w x) ^ 2 := by
      rw [← hs2]; exact intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => by
        rw [uIoc_of_le (by linarith)] at hy; simp [gOdd, not_le.mpr hy.1, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hi1, hi2]
    field_simp [hL.ne']; ring

theorem cosine_parseval {p : Model} (hL : 0 < p.L) {w : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2)))) :
    Summable (fun j : ℕ => ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L) ^ 2) ∧
    ∑' j : ℕ, ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L) ^ 2 =
      (∫ x in -(p.L / 2)..(p.L / 2), (w x) ^ 2) / p.L := by
  have hT : (0 : ℝ) < 2 * p.L := by linarith
  have hw_int : IntervalIntegrable w volume (-(p.L / 2)) (p.L / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]; exact hw.integrable one_le_two
  have hE := (memLp_even_odd hL hw).1
  have hterm : ∀ k : ℤ, ‖fourierCoeffOn hT (wEven p w) k‖ ^ 2 =
      if k = 0 then ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p 0 x) / p.L) ^ 2
      else ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p k.natAbs x) / p.L) ^ 2 / 2 := fun k => by
    rw [fourierCoeffOn_wEven hL hw_int k, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    split_ifs with hk
    · subst hk; simp [mode]
    · rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_pow]; ring
  have hsum_int : Summable (fun k : ℤ => ‖fourierCoeffOn hT (wEven p w) k‖ ^ 2) :=
    (hasSum_sq_fourierCoeffOn hT hE).summable
  have hsum_nat : Summable (fun j : ℕ => ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p j x) / p.L) ^ 2) := by
    refine ((hsum_int.comp_injective (Nat.cast_injective (R := ℤ))).mul_left 2).of_nonneg_of_le
      (fun _ => sq_nonneg _) fun j => ?_
    have := hterm (j : ℤ); simp only [Int.natCast_eq_zero, Int.natAbs_natCast] at this
    rw [Function.comp_apply, this]
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]; linarith [sq_nonneg ((∫ x in -(p.L / 2)..(p.L / 2), w x * mode p 0 x) / p.L)]
    · simp only [hj, ↓reduceIte]; ring_nf; rfl
  refine ⟨hsum_nat, ?_⟩
  rw [← tsum_int_pair hsum_nat, ← tsum_congr hterm, tsum_sq_fourierCoeffOn hT hE, sub_zero, smul_eq_mul]
  exact (integral_sq_even_odd hL hw).1

theorem sine_parseval {p : Model} (hL : 0 < p.L) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc (-(p.L / 2)) (p.L / 2)))) :
    Summable (fun j : ℕ => ((∫ x in -(p.L / 2)..(p.L / 2), g x * sinMode p j x) / p.L) ^ 2) ∧
    ∑' j : ℕ, ((∫ x in -(p.L / 2)..(p.L / 2), g x * sinMode p j x) / p.L) ^ 2 =
      (∫ x in -(p.L / 2)..(p.L / 2), (g x) ^ 2) / p.L := by
  have hT : (0 : ℝ) < 2 * p.L := by linarith
  have hg_int : IntervalIntegrable g volume (-(p.L / 2)) (p.L / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]; exact hg.integrable one_le_two
  have hE := (memLp_even_odd hL hg).2
  have hterm : ∀ k : ℤ, ‖fourierCoeffOn hT (gOdd p g) k‖ ^ 2 =
      if k = 0 then ((∫ x in -(p.L / 2)..(p.L / 2), g x * sinMode p 0 x) / p.L) ^ 2
      else ((∫ x in -(p.L / 2)..(p.L / 2), g x * sinMode p k.natAbs x) / p.L) ^ 2 / 2 := fun k => by
    rw [fourierCoeffOn_gOdd hL hg_int k, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    split_ifs with hk
    · subst hk; simp [sinMode]
    · have hsg : ((k.sign : ℝ)) ^ 2 = 1 := by
        rcases lt_or_gt_of_ne hk with h | h
        · simp [Int.sign_eq_neg_one_of_neg h]
        · simp [Int.sign_eq_one_of_pos h]
      rw [div_pow, mul_pow, hsg, one_mul, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_pow]; ring
  have hsum_int : Summable (fun k : ℤ => ‖fourierCoeffOn hT (gOdd p g) k‖ ^ 2) :=
    (hasSum_sq_fourierCoeffOn hT hE).summable
  have hsum_nat : Summable (fun j : ℕ => ((∫ x in -(p.L / 2)..(p.L / 2), g x * sinMode p j x) / p.L) ^ 2) := by
    refine ((hsum_int.comp_injective (Nat.cast_injective (R := ℤ))).mul_left 2).of_nonneg_of_le
      (fun _ => sq_nonneg _) fun j => ?_
    have := hterm (j : ℤ); simp only [Int.natCast_eq_zero, Int.natAbs_natCast] at this
    rw [Function.comp_apply, this]
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]; linarith [sq_nonneg ((∫ x in -(p.L / 2)..(p.L / 2), g x * sinMode p 0 x) / p.L)]
    · simp only [hj, ↓reduceIte]; ring_nf; rfl
  refine ⟨hsum_nat, ?_⟩
  rw [← tsum_int_pair hsum_nat, ← tsum_congr hterm, tsum_sq_fourierCoeffOn hT hE, sub_zero, smul_eq_mul]
  exact (integral_sq_even_odd hL hg).2

/-! ### Continuous representative `valueCLM` (Sobolev embedding `H¹ ↪ C⁰`) -/

theorem continuous_value {p : Model} (hL : 0 < p.L) (u : X) : Continuous (value p u) :=
  continuous_tsum (fun j => continuous_const.mul (continuous_mode p j))
    ((summable_abs_coef hL u).mul_left (Real.sqrt 2))
    fun j x => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |coef p u j| * |mode p j x|
          ≤ |coef p u j| * Real.sqrt 2 := mul_le_mul_of_nonneg_left (mode_abs_le p j x) (abs_nonneg _)
        _ = Real.sqrt 2 * |coef p u j| := mul_comm _ _

theorem value_add {p : Model} (hL : 0 < p.L) (u v : X) (x : ℝ) :
    value p (u + v) x = value p u x + value p v x := by
  have hs : ∀ w : X, Summable fun j => coef p w j * mode p j x := fun w =>
    Summable.of_norm (((summable_abs_coef hL w).mul_left (Real.sqrt 2)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun j => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |coef p w j| * |mode p j x|
            ≤ |coef p w j| * Real.sqrt 2 := mul_le_mul_of_nonneg_left (mode_abs_le p j x) (abs_nonneg _)
          _ = Real.sqrt 2 * |coef p w j| := mul_comm _ _)
  unfold value; rw [← (hs u).tsum_add (hs v)]
  exact tsum_congr fun j => by simp only [coef, lp.coeFn_add, Pi.add_apply, add_div, add_mul]

theorem value_smul (p : Model) (c : ℝ) (u : X) (x : ℝ) :
    value p (c • u) x = c * value p u x := by
  unfold value; rw [← tsum_mul_left]
  exact tsum_congr fun j => by simp only [coef, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem value_zero (p : Model) (x : ℝ) : value p 0 x = 0 := by simp [value, coef]

theorem value_flat (p : Model) (b : ℝ) (x : ℝ) : value p (flat b) x = b := by
  unfold value; rw [tsum_eq_single 0]
  · unfold coef mode; rw [flat_apply, ite_eq_left rfl, q_zero]; simp
  · intro j hj; simp [coef, flat_apply, hj]

/-- Standalone helper: continuous Sobolev embedding `X →L[ℝ] C([-L/2, L/2], ℝ)`. -/
def valueCLM (p : Model) (hL : 0 < p.L) : X →L[ℝ] C(domK p, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun x => value p u x.val, (continuous_value hL u).comp continuous_subtype_val⟩
      map_add' := fun u v => by ext x; exact value_add hL u v x.val
      map_smul' := fun c u => by ext x; exact value_smul p c u x.val }
    (Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹))
    (fun u => by
      haveI := domK_nonempty p hL
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro x; exact value_abs_le hL u x.val)

theorem sobolev_embed_continuous (p : Model) (hL : 0 < p.L) :
    ∃ C > (0 : ℝ), ∀ u : X, ∀ x : ℝ, |value p u x| ≤ C * ‖u‖ :=
  ⟨Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹), by
    have hsum := summable_inv_q hL
    have hpos : 0 < ∑' j : ℕ, (q p j)⁻¹ := lt_of_lt_of_le (inv_pos.mpr (q_pos p 0))
      (hsum.le_tsum 0 fun _ _ => inv_nonneg.mpr (q_pos p _).le)
    positivity, value_abs_le hL⟩

/-! ### `analysis_value_eq` and `analysis_mul_eq_specMul` -/

theorem analysis_value_eq {p : Model} (hL : 0 < p.L) (u : X) (j : ℕ) :
    analysis p (value p u) j = u j := by
  have hswap : ∫ x in -(p.L / 2)..(p.L / 2), (∑' i : ℕ, coef p u i * mode p i x) * mode p j x =
      ∑' i : ℕ, ∫ x in -(p.L / 2)..(p.L / 2), coef p u i * (mode p i x * mode p j x) := by
    have hab : -(p.L / 2) ≤ p.L / 2 := by linarith
    have heq : (fun x => (∑' i : ℕ, coef p u i * mode p i x) * mode p j x) =
        fun x => ∑' i : ℕ, coef p u i * (mode p i x * mode p j x) := by
      funext x; rw [← tsum_mul_right]; exact tsum_congr fun i => by ring
    rw [heq]
    have hl : ∫ x in -(p.L / 2)..(p.L / 2), ∑' i : ℕ, coef p u i * (mode p i x * mode p j x) =
        ∫ x in Ioc (-(p.L / 2)) (p.L / 2), ∑' i : ℕ, coef p u i * (mode p i x * mode p j x) :=
      intervalIntegral.integral_of_le hab
    rw [hl]
    have hr : (∑' i : ℕ, ∫ x in -(p.L / 2)..(p.L / 2), coef p u i * (mode p i x * mode p j x)) =
        ∑' i : ℕ, ∫ x in Ioc (-(p.L / 2)) (p.L / 2), coef p u i * (mode p i x * mode p j x) :=
      tsum_congr fun i => intervalIntegral.integral_of_le hab
    rw [hr]
    refine integral_tsum (fun i => (Continuous.aestronglyMeasurable (by
      exact continuous_const.mul ((continuous_mode p i).mul (continuous_mode p j))))) ?_
    have hle : ∀ i : ℕ, ∫⁻ x in Ioc (-(p.L / 2)) (p.L / 2),
        ‖coef p u i * (mode p i x * mode p j x)‖ₑ ≤
        ENNReal.ofReal (|coef p u i| * 2 * p.L) := fun i => by
      calc _ ≤ ∫⁻ _x in Ioc (-(p.L / 2)) (p.L / 2), ENNReal.ofReal (|coef p u i| * 2) := by
            refine setLIntegral_mono' measurableSet_Ioc fun x _ => ?_
            rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_mul, abs_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            have hprod : |mode p i x| * |mode p j x| ≤ 2 := by
              calc _ ≤ Real.sqrt 2 * Real.sqrt 2 :=
                    mul_le_mul (mode_abs_le p i x) (mode_abs_le p j x) (abs_nonneg _) (Real.sqrt_nonneg 2)
                _ = 2 := Real.mul_self_sqrt (by norm_num)
            nlinarith [abs_nonneg (coef p u i)]
        _ = ENNReal.ofReal (|coef p u i| * 2) * volume (Ioc (-(p.L / 2)) (p.L / 2)) := setLIntegral_const _ _
        _ = ENNReal.ofReal (|coef p u i| * 2 * p.L) := by
            rw [Real.volume_Ioc, show p.L / 2 - -(p.L / 2) = p.L by ring,
              ← ENNReal.ofReal_mul (by positivity)]
    exact (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        (((summable_abs_coef hL u).mul_right 2).mul_right p.L)]
      exact ENNReal.ofReal_lt_top)).ne
  unfold analysis value
  rw [hswap, tsum_eq_single j]
  · rw [intervalIntegral.integral_const_mul,
      show Real.sqrt (q p j) * (coef p u j * ∫ x in -(p.L / 2)..(p.L / 2), mode p j x * mode p j x) / p.L =
        Real.sqrt (q p j) * coef p u j * ((∫ x in -(p.L / 2)..(p.L / 2), mode p j x * mode p j x) / p.L) by ring,
      integral_mode_mul_mode hL j j, if_pos rfl, mul_one, coef,
      mul_div_cancel₀ _ (Real.sqrt_pos_of_pos (q_pos p j)).ne']
  · intro i hij
    rw [intervalIntegral.integral_const_mul,
      show coef p u i * ∫ x in -(p.L / 2)..(p.L / 2), mode p i x * mode p j x =
        coef p u i * p.L * ((∫ x in -(p.L / 2)..(p.L / 2), mode p i x * mode p j x) / p.L) by
          field_simp [hL.ne'],
      integral_mode_mul_mode hL i j, if_neg hij, mul_zero]

private lemma evenCoef_cos_pair {p : Model} (u : X) (x θ : ℝ)
    (hθ : θ = Real.pi * (x + p.L / 2) / p.L) (n : ℕ+) :
    evenCoef (coef p u) (n.val : ℤ) * Real.cos ((n.val : ℝ) * θ) +
    evenCoef (coef p u) (-(n.val : ℤ)) * Real.cos ((-(n.val : ℝ)) * θ) =
      coef p u n.val * mode p n.val x := by
  rw [evenCoef_neg, neg_mul, Real.cos_neg]
  have hne : (n.val : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  simp only [evenCoef, hne, ↓reduceIte, Int.natAbs_natCast, mode, n.ne_zero]
  rw [show (n.val : ℝ) * Real.pi * (x + p.L / 2) / p.L = (n.val : ℝ) * θ by rw [hθ]; ring]
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff hs2_ne]; exact (Real.mul_self_sqrt (by norm_num)).symm
  calc coef p u n.val / Real.sqrt 2 * Real.cos ((n.val : ℝ) * θ) +
      coef p u n.val / Real.sqrt 2 * Real.cos ((n.val : ℝ) * θ)
      = coef p u n.val * ((2 / Real.sqrt 2) * Real.cos ((n.val : ℝ) * θ)) := by ring
    _ = coef p u n.val * (Real.sqrt 2 * Real.cos ((n.val : ℝ) * θ)) := by rw [h2]

private lemma tsum_evenCoef_cos {p : Model} (hL : 0 < p.L) (u : X) (x : ℝ) :
    ∑' k : ℤ, evenCoef (coef p u) k * Real.cos ((k : ℝ) * (Real.pi * (x + p.L / 2) / p.L)) =
      value p u x := by
  have hsum : Summable fun k : ℤ =>
      evenCoef (coef p u) k * Real.cos ((k : ℝ) * (Real.pi * (x + p.L / 2) / p.L)) :=
    (summable_abs_evenCoef (summable_abs_coef hL u)).of_norm_bounded fun k => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [tsum_int_eq_zero_add_tsum_pnat hsum]
  have h0 : evenCoef (coef p u) 0 * Real.cos (((0 : ℤ) : ℝ) * (Real.pi * (x + p.L / 2) / p.L)) =
      coef p u 0 * mode p 0 x := by simp [evenCoef_zero, mode]
  rw [h0]
  have hpair : ∀ n : ℕ+,
      evenCoef (coef p u) (n.val : ℤ) * Real.cos (((n.val : ℤ) : ℝ) * (Real.pi * (x + p.L / 2) / p.L)) +
      evenCoef (coef p u) (-(n.val : ℤ)) * Real.cos (((-(n.val : ℤ)) : ℝ) * (Real.pi * (x + p.L / 2) / p.L)) =
        coef p u n.val * mode p n.val x := fun n => by
    push_cast; exact evenCoef_cos_pair u x _ rfl n
  have h1 : (∑' n : ℕ+,
      (evenCoef (coef p u) (n.val : ℤ) * Real.cos (((n.val : ℤ) : ℝ) * (Real.pi * (x + p.L / 2) / p.L)) +
       evenCoef (coef p u) (-(n.val : ℤ)) * Real.cos (((-(n.val : ℤ)) : ℝ) * (Real.pi * (x + p.L / 2) / p.L)))) =
      ∑' n : ℕ, coef p u (n + 1) * mode p (n + 1) x := by
    rw [tsum_congr hpair]
    exact (Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ => coef p u n.val * mode p n.val x)).symm
  have hv_sum : Summable fun j : ℕ => coef p u j * mode p j x :=
    Summable.of_norm (((summable_abs_coef hL u).mul_left (Real.sqrt 2)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun j => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |coef p u j| * |mode p j x|
            ≤ |coef p u j| * Real.sqrt 2 := mul_le_mul_of_nonneg_left (mode_abs_le p j x) (abs_nonneg _)
          _ = Real.sqrt 2 * |coef p u j| := mul_comm _ _)
  have hp_pos : Summable fun n : ℕ+ =>
      evenCoef (coef p u) (n.val : ℤ) * Real.cos (((n.val : ℤ) : ℝ) * (Real.pi * (x + p.L / 2) / p.L)) :=
    (hsum.comp_injective fun a b h => PNat.eq (by exact_mod_cast h))
  have hp_neg : Summable fun n : ℕ+ =>
      evenCoef (coef p u) (-(n.val : ℤ)) * Real.cos (((-(n.val : ℤ)) : ℝ) * (Real.pi * (x + p.L / 2) / p.L)) :=
    (hsum.comp_injective fun a b h => PNat.eq (by exact_mod_cast neg_injective h))
  rw [add_assoc]
  have hcomb : (∑' n : ℕ+, evenCoef (coef p u) (n.val : ℤ) *
        Real.cos (((n.val : ℤ) : ℝ) * (Real.pi * (x + p.L / 2) / p.L))) +
      (∑' n : ℕ+, evenCoef (coef p u) (-(n.val : ℤ)) *
        Real.cos (((-(n.val : ℤ)) : ℝ) * (Real.pi * (x + p.L / 2) / p.L))) =
      ∑' n : ℕ, coef p u (n + 1) * mode p (n + 1) x := by
    rw [← hp_pos.tsum_add hp_neg, h1]
  push_cast at hcomb ⊢
  rw [hcomb]
  exact hv_sum.tsum_eq_zero_add.symm

theorem value_specMul {p : Model} (hL : 0 < p.L) (u v : X) (x : ℝ) :
    value p (specMul p u v) x = value p u x * value p v x := by
  set θ : ℝ := Real.pi * (x + p.L / 2) / p.L
  let e : ℤ → ℂ := fun k => Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)
  have hval_c : ∀ w : X, ∑' k : ℤ, (evenCoef (coef p w) k : ℂ) * e k = (value p w x : ℂ) := fun w => by
    have ha := summable_abs_evenCoef (summable_abs_coef hL w)
    have hre : Summable fun k : ℤ => ((evenCoef (coef p w) k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) :=
      Summable.of_norm (ha.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have him : Summable fun k : ℤ => Complex.I * ((evenCoef (coef p w) k * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) :=
      Summable.of_norm (ha.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    have hsin0 : ∑' k : ℤ, evenCoef (coef p w) k * Real.sin ((k : ℝ) * θ) = 0 := by
      have h := (Equiv.neg ℤ).tsum_eq (fun k : ℤ => evenCoef (coef p w) k * Real.sin ((k : ℝ) * θ))
      have hodd : ∀ k : ℤ, evenCoef (coef p w) (-k) * Real.sin (((-k : ℤ) : ℝ) * θ) =
          -(evenCoef (coef p w) k * Real.sin ((k : ℝ) * θ)) := fun k => by
        rw [evenCoef_neg]; push_cast; rw [neg_mul, Real.sin_neg]; ring
      simp_rw [Equiv.neg_apply, hodd, tsum_neg] at h; linarith
    have hexp : (fun k : ℤ => (evenCoef (coef p w) k : ℂ) * e k) =
        fun k : ℤ => ((evenCoef (coef p w) k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) +
          Complex.I * ((evenCoef (coef p w) k * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) := by
      funext k; simp only [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
    rw [hexp, hre.tsum_add him, tsum_mul_left, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum,
      hsin0, Complex.ofReal_zero, mul_zero, add_zero, tsum_evenCoef_cos hL w x]
  have ha := summable_abs_evenCoef (summable_abs_coef hL u)
  have hb := summable_abs_evenCoef (summable_abs_coef hL v)
  have hca : Summable fun k : ℤ => ‖(evenCoef (coef p u) k : ℂ) * e k‖ :=
    ha.congr fun k => by rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
  have hcb : Summable fun k : ℤ => ‖(evenCoef (coef p v) k : ℂ) * e k‖ :=
    hb.congr fun k => by rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
  have hprod : ((value p u x * value p v x : ℝ) : ℂ) =
      ∑' m : ℤ, ((∑' k : ℤ, evenCoef (coef p u) k * evenCoef (coef p v) (m - k) : ℝ) : ℂ) * e m := by
    rw [Complex.ofReal_mul, ← hval_c u, ← hval_c v, tsum_mul_tsum_of_summable_norm hca hcb]
    let bij : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun q => (q.1 + q.2, q.1)
        invFun := fun q => (q.2, q.1 - q.2)
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun ⟨_, _⟩ => by simp }
    have hnorm_prod : Summable fun q : ℤ × ℤ =>
        ‖((evenCoef (coef p u) q.1 : ℂ) * e q.1) * ((evenCoef (coef p v) q.2 : ℂ) * e q.2)‖ := by
      refine (ha.mul_of_nonneg hb (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).congr fun q => ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]
    have hsumm : Summable fun q : ℤ × ℤ =>
        ((evenCoef (coef p u) q.2 * evenCoef (coef p v) (q.1 - q.2) : ℝ) : ℂ) * e q.1 := by
      refine Summable.of_norm ((hnorm_prod.comp_injective bij.symm.injective).congr fun ⟨m, k⟩ => ?_)
      simp only [Function.comp_apply, bij, Equiv.coe_fn_symm_mk]
      have he : e k * e (m - k) = e m := by
        simp only [e, ← Complex.exp_add]; congr 1; push_cast; ring
      have hf : ((evenCoef (coef p u) k : ℂ) * e k) * ((evenCoef (coef p v) (m - k) : ℂ) * e (m - k)) =
          ((evenCoef (coef p u) k * evenCoef (coef p v) (m - k) : ℝ) : ℂ) * e m := by
        push_cast; rw [← he]; ring
      rw [hf]
    rw [← bij.symm.tsum_eq]
    have hterm : (fun q : ℤ × ℤ =>
        ((evenCoef (coef p u) (bij.symm q).1 : ℂ) * e (bij.symm q).1) *
        ((evenCoef (coef p v) (bij.symm q).2 : ℂ) * e (bij.symm q).2)) =
        fun q : ℤ × ℤ => ((evenCoef (coef p u) q.2 * evenCoef (coef p v) (q.1 - q.2) : ℝ) : ℂ) * e q.1 := by
      funext ⟨m, k⟩
      have he : e k * e (m - k) = e m := by
        simp only [e, ← Complex.exp_add]; congr 1; push_cast; ring
      simp only [bij, Equiv.coe_fn_symm_mk]; push_cast; rw [← he]; ring
    rw [hterm, hsumm.tsum_prod]
    exact tsum_congr fun m => by
      rw [show (fun k : ℤ => ((evenCoef (coef p u) k * evenCoef (coef p v) (m - k) : ℝ) : ℂ) * e m) =
        fun k : ℤ => ((evenCoef (coef p u) k * evenCoef (coef p v) (m - k) : ℝ) : ℂ) * e m from rfl,
        tsum_mul_right, ← Complex.ofReal_tsum]
  have hspec_mem : Memℓp (fun m => Real.sqrt (q p m) * cosConv (coef p u) (coef p v) m) 2 :=
    ((specMul_bound hL zero_le_one u v (by simpa using summable_sq u) (by simpa using summable_sq v)).2 le_rfl).1
  have hcoef_eq : ∀ m : ℤ, evenCoef (coef p (specMul p u v)) m =
      ∑' k : ℤ, evenCoef (coef p u) k * evenCoef (coef p v) (m - k) := fun m => by
    have hpos : ∀ r : ℕ, coef p (specMul p u v) r = cosConv (coef p u) (coef p v) r := fun r => by
      unfold coef specMul
      rw [bundle_apply_of_mem hspec_mem, mul_div_cancel_left₀ _ (Real.sqrt_pos_of_pos (q_pos p r)).ne']
      rfl
    have hsym : ∑' k : ℤ, evenCoef (coef p u) k * evenCoef (coef p v) (m - k) =
        evenConv (evenCoef (coef p u)) (evenCoef (coef p v)) m.natAbs := by
      unfold evenConv
      rcases Int.natAbs_eq m with h | h
      · exact tsum_congr fun k => by rw [← h]
      · have hneg := (Equiv.neg ℤ).tsum_eq
          (fun k : ℤ => evenCoef (coef p u) k * evenCoef (coef p v) (-(m.natAbs : ℤ) - k))
        calc ∑' k : ℤ, evenCoef (coef p u) k * evenCoef (coef p v) (m - k)
            = ∑' k : ℤ, evenCoef (coef p u) k * evenCoef (coef p v) (-(m.natAbs : ℤ) - k) :=
              tsum_congr fun k => by conv_lhs => rw [h]
          _ = ∑' k : ℤ, evenCoef (coef p u) (-k) * evenCoef (coef p v) (-(m.natAbs : ℤ) - -k) :=
              hneg.symm
          _ = ∑' k : ℤ, evenCoef (coef p u) k * evenCoef (coef p v) ((m.natAbs : ℤ) - k) :=
              tsum_congr fun k => by
                rw [evenCoef_neg, show -(m.natAbs : ℤ) - -k = -((m.natAbs : ℤ) - k) by ring, evenCoef_neg]
    rw [hsym]
    by_cases hm : m = 0
    · subst hm; rw [evenCoef_zero, hpos 0]; unfold cosConv; simp
    · have hna : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
      change (if m = 0 then coef p (specMul p u v) 0 else coef p (specMul p u v) m.natAbs / Real.sqrt 2) = _
      rw [ite_eq_right hm, hpos m.natAbs]; unfold cosConv
      rw [ite_eq_right hna, mul_div_cancel_left₀ _ (by positivity : Real.sqrt 2 ≠ 0)]
  have hrhs : ∑' m : ℤ, ((∑' k : ℤ, evenCoef (coef p u) k * evenCoef (coef p v) (m - k) : ℝ) : ℂ) * e m =
      (value p (specMul p u v) x : ℂ) := by
    rw [← hval_c (specMul p u v)]
    exact tsum_congr fun m => by rw [hcoef_eq m]
  exact Complex.ofReal_injective (hprod.trans hrhs).symm

theorem analysis_mul_eq_specMul {p : Model} (hL : 0 < p.L) (u v : X) (j : ℕ) :
    analysis p (fun x => value p u x * value p v x) j = specMul p u v j := by
  have heq : (fun x => value p u x * value p v x) = value p (specMul p u v) := by
    funext x; exact (value_specMul hL u v x).symm
  rw [heq]; exact analysis_value_eq hL (specMul p u v) j

end FoldExit.Spectral
