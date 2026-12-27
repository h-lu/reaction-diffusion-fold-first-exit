module

public import Statement
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Neumann spectral Sobolev scale, heat semigroup, and cosine algebra bounds

Implements the weighted spectral Sobolev spaces `Xs p s` (`s : ℝ`), continuous
linear operators (`projCLM`, `QCLM`, `flatCLM`, `avgCLM`, `downCLM`, `heatCLM`),
all heat semigroup estimates (3.1), spectral interpolation, the cosine mode
multiplication law, and the product/algebra estimates (3.2) and (7.9a).
-/

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped Real ENNReal NNReal
set_option autoImplicit false

namespace FoldExit.Spectral

/-! ### Basic properties of Neumann eigenvalues `μ` and weights `q` -/

theorem mu_nonneg (p : Model) (j : ℕ) : 0 ≤ μ p j := sq_nonneg _

theorem mu_zero (p : Model) : μ p 0 = 0 := by simp [μ]

theorem mu_pos {p : Model} (hL : 0 < p.L) {j : ℕ} (hj : 0 < j) : 0 < μ p j := by
  unfold μ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hjr : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  positivity

theorem mu_mono (p : Model) {i j : ℕ} (hij : i ≤ j) : μ p i ≤ μ p j := by
  unfold μ
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hj : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  rcases le_or_gt p.L 0 with hL | hL
  · by_cases hL0 : p.L = 0
    · simp [hL0]
    · have hsq : ∀ k : ℕ, (k * Real.pi / p.L) ^ 2 = (k * Real.pi / (-p.L)) ^ 2 := by
        intro k; ring
      rw [hsq i, hsq j]
      have hLn : 0 < -p.L := neg_pos.mpr (lt_of_le_of_ne hL hL0)
      have h1 : (i : ℝ) * Real.pi / (-p.L) ≤ (j : ℝ) * Real.pi / (-p.L) := by gcongr
      exact pow_le_pow_left₀ (by positivity) h1 2
  · have h1 : (i : ℝ) * Real.pi / p.L ≤ (j : ℝ) * Real.pi / p.L := by gcongr
    exact pow_le_pow_left₀ (by positivity) h1 2

theorem mu_one_le {p : Model} {j : ℕ} (hj : 1 ≤ j) : μ p 1 ≤ μ p j :=
  mu_mono p hj

theorem q_ge_one (p : Model) (j : ℕ) : 1 ≤ q p j := by
  unfold q; linarith [mu_nonneg p j]

theorem q_pos (p : Model) (j : ℕ) : 0 < q p j :=
  lt_of_lt_of_le zero_lt_one (q_ge_one p j)

theorem q_zero (p : Model) : q p 0 = 1 := by simp [q, mu_zero]

theorem q_mono (p : Model) {i j : ℕ} (hij : i ≤ j) : q p i ≤ q p j := by
  unfold q; linarith [mu_mono p hij]

theorem q_rpow_pos (p : Model) (j : ℕ) (s : ℝ) : 0 < q p j ^ s :=
  Real.rpow_pos_of_pos (q_pos p j) s

/-- Peetre-type inequality for `q`: `q(i + j) ≤ 2 * (q i + q j)`. -/
theorem q_add_le (p : Model) (i j : ℕ) : q p (i + j) ≤ 2 * (q p i + q p j) := by
  unfold q μ
  have h : (((i + j : ℕ) : ℝ) * Real.pi / p.L) ^ 2 ≤
      2 * ((i * Real.pi / p.L) ^ 2 + (j * Real.pi / p.L) ^ 2) := by
    set a := (i : ℝ) * Real.pi / p.L
    set b := (j : ℝ) * Real.pi / p.L
    have : (((i + j : ℕ) : ℝ) * Real.pi / p.L) = a + b := by push_cast [a, b]; ring
    rw [this]; nlinarith [sq_nonneg (a - b)]
  linarith

/-- Symmetric Peetre inequality: `q_k^s ≤ C_s * (q_i^s + q_j^s)` whenever `k ≤ i + j`. -/
theorem q_rpow_add_le (p : Model) (s : ℝ) (hs : 0 ≤ s) {i j k : ℕ} (hk : k ≤ i + j) :
    q p k ^ s ≤ (4 : ℝ) ^ s * (q p i ^ s + q p j ^ s) := by
  have h1 : q p k ≤ 4 * max (q p i) (q p j) := by
    calc q p k ≤ q p (i + j) := q_mono p hk
      _ ≤ 2 * (q p i + q p j) := q_add_le p i j
      _ ≤ 2 * (max (q p i) (q p j) + max (q p i) (q p j)) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = 4 * max (q p i) (q p j) := by ring
  calc q p k ^ s
      ≤ (4 * max (q p i) (q p j)) ^ s := Real.rpow_le_rpow (q_pos p k).le h1 hs
    _ = (4 : ℝ) ^ s * (max (q p i) (q p j)) ^ s :=
        Real.mul_rpow (by norm_num) (le_trans (q_pos p i).le (le_max_left _ _))
    _ ≤ (4 : ℝ) ^ s * (q p i ^ s + q p j ^ s) := by
        gcongr
        rcases max_cases (q p i) (q p j) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; linarith [q_rpow_pos p j s]
        · rw [h]; linarith [q_rpow_pos p i s]

theorem summable_inv_q {p : Model} (hL : 0 < p.L) : Summable fun j : ℕ => (q p j)⁻¹ := by
  rw [← summable_nat_add_iff 1]
  have hsq : Summable fun j : ℕ => ((p.L / Real.pi) ^ 2) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      Nat.succ_injective).mul_left _
  refine Summable.of_nonneg_of_le (fun j => inv_nonneg.mpr (q_pos p (j + 1)).le) ?_ hsq
  intro j
  have hmu : 0 < μ p (j + 1) := mu_pos hL (Nat.succ_pos j)
  have hle : μ p (j + 1) ≤ q p (j + 1) := by unfold q; linarith
  calc (q p (j + 1))⁻¹ ≤ (μ p (j + 1))⁻¹ := inv_anti₀ hmu hle
    _ = (p.L / Real.pi) ^ 2 * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
        unfold μ
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        field_simp [hL.ne', hpi, hj]

theorem summable_q_rpow_neg {p : Model} (hL : 0 < p.L) {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun j : ℕ => q p j ^ (-s) := by
  rw [← summable_nat_add_iff 1]
  have hp : 1 < 2 * s := by linarith
  have hsq : Summable fun j : ℕ => ((p.L / Real.pi) ^ (2 * s)) * (1 / ((j + 1 : ℕ) : ℝ) ^ (2 * s)) :=
    ((Real.summable_one_div_nat_rpow.mpr hp).comp_injective Nat.succ_injective).mul_left _
  refine Summable.of_nonneg_of_le (fun j => (q_rpow_pos p (j + 1) (-s)).le) ?_ hsq
  intro j
  have hmu : 0 < μ p (j + 1) := mu_pos hL (Nat.succ_pos j)
  have hle : μ p (j + 1) ≤ q p (j + 1) := by unfold q; linarith
  have hs0 : 0 ≤ s := by linarith
  calc q p (j + 1) ^ (-s)
      = (q p (j + 1) ^ s)⁻¹ := Real.rpow_neg (q_pos p (j + 1)).le s
    _ ≤ (μ p (j + 1) ^ s)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hmu s)
        (Real.rpow_le_rpow hmu.le hle hs0)
    _ = ((p.L / Real.pi) ^ (2 * s)) * (1 / ((j + 1 : ℕ) : ℝ) ^ (2 * s)) := by
        unfold μ
        have hpos_j : (0 : ℝ) < (j + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos j)
        have hpi : 0 < Real.pi := Real.pi_pos
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        push_cast
        rw [Real.div_rpow (by positivity) hL.le, Real.div_rpow hL.le hpi.le,
          show (((j : ℝ) + 1) * Real.pi) ^ (2 * s) =
            ((j : ℝ) + 1) ^ (2 * s) * Real.pi ^ (2 * s) by
            exact Real.mul_rpow (by positivity) hpi.le]
        field_simp [(Real.rpow_pos_of_pos hL _).ne', (Real.rpow_pos_of_pos hpi _).ne',
          (Real.rpow_pos_of_pos hpos_j _).ne']

/-! ### `bundle` and `Memℓp` helpers -/

theorem memℓp_two_iff_summable (c : ℕ → ℝ) : Memℓp c 2 ↔ Summable fun j => (c j) ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp [sq_abs]

theorem bundle_apply_of_mem {c : ℕ → ℝ} (hc : Memℓp c 2) (j : ℕ) : bundle c j = c j := by
  simp [bundle, hc]

theorem bundle_ext_of_mem {c : ℕ → ℝ} (hc : Memℓp c 2) : (bundle c : ℕ → ℝ) = c :=
  funext (bundle_apply_of_mem hc)

theorem norm_sq_eq_tsum (u : X) : ‖u‖ ^ 2 = ∑' j : ℕ, (u j) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
  simpa [sq_abs] using h

theorem summable_sq (u : X) : Summable fun j : ℕ => (u j) ^ 2 :=
  (memℓp_two_iff_summable (u : ℕ → ℝ)).mp (lp.memℓp u)

theorem memℓp_of_le_mul {u : X} {c : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j, |c j| ≤ M * |u j|) : Memℓp c 2 := by
  rw [memℓp_two_iff_summable]
  refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_)
    ((summable_sq u).mul_left (M ^ 2))
  have hj : |c j| ≤ |M * u j| := by rw [abs_mul, abs_of_nonneg hM]; exact h j
  simpa [mul_pow] using sq_le_sq.mpr hj

theorem norm_bundle_le_of_le_mul {u : X} {c : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j, |c j| ≤ M * |u j|) : ‖bundle c‖ ≤ M * ‖u‖ := by
  have hc := memℓp_of_le_mul hM h
  have hsq : ‖bundle c‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_tsum, norm_sq_eq_tsum, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j => ?_)
      (summable_sq (bundle c)) ((summable_sq u).mul_left (M ^ 2))
    rw [bundle_apply_of_mem hc]
    have hj : |c j| ≤ |M * u j| := by rw [abs_mul, abs_of_nonneg hM]; exact h j
    simpa [mul_pow] using sq_le_sq.mpr hj
  nlinarith [norm_nonneg (bundle c), mul_nonneg hM (norm_nonneg u)]

/-- Diagonal multiplier operator on `X`. -/
def diagCLM (m : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hm : ∀ j, |m j| ≤ M) : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun u => bundle (fun j => m j * u j)
      map_add' := fun u v => by
        have hu := memℓp_of_le_mul hM (u := u) (c := fun j => m j * u j) fun j => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hm j) (abs_nonneg _)
        have hv := memℓp_of_le_mul hM (u := v) (c := fun j => m j * v j) fun j => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hm j) (abs_nonneg _)
        have huv := memℓp_of_le_mul hM (u := u + v) (c := fun j => m j * (u + v) j) fun j => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hm j) (abs_nonneg _)
        ext j
        change bundle (fun k => m k * (u + v) k) j =
          bundle (fun k => m k * u k) j + bundle (fun k => m k * v k) j
        rw [bundle_apply_of_mem huv, bundle_apply_of_mem hu, bundle_apply_of_mem hv]
        simp [mul_add]
      map_smul' := fun r u => by
        have hu := memℓp_of_le_mul hM (u := u) (c := fun j => m j * u j) fun j => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hm j) (abs_nonneg _)
        have hru := memℓp_of_le_mul hM (u := r • u) (c := fun j => m j * (r • u) j) fun j => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hm j) (abs_nonneg _)
        ext j
        change bundle (fun k => m k * (r • u) k) j = r * bundle (fun k => m k * u k) j
        rw [bundle_apply_of_mem hru, bundle_apply_of_mem hu]
        simp; ring }
    M fun u => norm_bundle_le_of_le_mul hM fun j => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hm j) (abs_nonneg _)

theorem diagCLM_apply (m : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hm : ∀ j, |m j| ≤ M)
    (u : X) (j : ℕ) : diagCLM m M hM hm u j = m j * u j := by
  change bundle (fun j => m j * u j) j = m j * u j
  exact bundle_apply_of_mem (memℓp_of_le_mul hM fun k => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hm k) (abs_nonneg _)) j

theorem norm_diagCLM_le (m : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hm : ∀ j, |m j| ≤ M) :
    ‖diagCLM m M hM hm‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM _

/-! ### Standard `X` continuous linear operators -/

theorem memℓp_flat (b : ℝ) : Memℓp (fun j : ℕ => if j = 0 then b else 0) 2 := by
  rw [memℓp_two_iff_summable]
  refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
  simp only [Finset.mem_singleton] at hj
  simp [hj]

theorem flat_apply (b : ℝ) (j : ℕ) : flat b j = if j = 0 then b else 0 :=
  bundle_apply_of_mem (memℓp_flat b) j

theorem flat_zero : flat 0 = 0 := by ext j; simp [flat_apply]

theorem flat_add (a b : ℝ) : flat (a + b) = flat a + flat b := by
  ext j; simp [flat_apply]; split_ifs <;> ring

theorem flat_smul (c b : ℝ) : flat (c * b) = c • flat b := by
  ext j; simp [flat_apply]

theorem norm_flat (b : ℝ) : ‖flat b‖ = |b| := by
  have hsq : ‖flat b‖ ^ 2 = |b| ^ 2 := by
    rw [norm_sq_eq_tsum, tsum_eq_single 0]
    · simp [flat_apply, sq_abs]
    · intro j hj; simp [flat_apply, hj]
  nlinarith [norm_nonneg (flat b), abs_nonneg b]

def flatCLM : ℝ →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := flat
      map_add' := flat_add
      map_smul' := fun c b => by simpa using flat_smul c b }
    1 fun b => by simp [norm_flat]

def avgCLM : X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := avg
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun u => by
      change |u 0| ≤ 1 * ‖u‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u 0

theorem avg_flat (b : ℝ) : avg (flat b) = b := by simp [avg, flat_apply]

theorem avg_Q (u : X) : avg (Q u) = 0 := by
  change u 0 - flat (avg u) 0 = 0
  simp [flat_apply, avg]

def QCLM : X →L[ℝ] X :=
  diagCLM (fun j => if j = 0 then 0 else 1) 1 zero_le_one fun j => by split_ifs <;> norm_num

theorem QCLM_eq_Q (u : X) : QCLM u = Q u := by
  ext j
  unfold QCLM
  rw [diagCLM_apply]
  change (if j = 0 then 0 else 1) * u j = u j - flat (avg u) j
  rw [flat_apply]
  by_cases hj : j = 0
  · subst hj; simp [avg]
  · simp [hj]

theorem Q_apply (u : X) (j : ℕ) : Q u j = if j = 0 then 0 else u j := by
  by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte]; change u 0 - flat (avg u) 0 = 0; simp [flat_apply, avg]
  · simp only [hj, ↓reduceIte]; change u j - flat (avg u) j = u j; simp [flat_apply, hj]

theorem Q_idem (u : X) : Q (Q u) = Q u := by
  ext j; simp only [Q_apply]; by_cases hj : j = 0 <;> simp [hj]

theorem norm_Q_le (u : X) : ‖Q u‖ ≤ ‖u‖ := by
  rw [← QCLM_eq_Q]
  exact (QCLM.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) (by
    unfold QCLM; exact norm_diagCLM_le _ _ _ _))

def projCLM (n : ℕ) : X →L[ℝ] X :=
  diagCLM (fun j => if n = 0 ∨ j < n then 1 else 0) 1 zero_le_one fun j => by split_ifs <;> norm_num

theorem projCLM_eq_proj (n : ℕ) (u : X) : projCLM n u = proj n u := by
  have hm := memℓp_of_le_mul (u := u) (c := fun j => if n = 0 ∨ j < n then u j else 0) zero_le_one
    fun j => by split_ifs <;> simp
  ext j
  unfold projCLM
  rw [diagCLM_apply, proj, bundle_apply_of_mem hm]
  by_cases hj : n = 0 ∨ j < n <;> simp [hj]

theorem proj_apply (n : ℕ) (u : X) (j : ℕ) :
    proj n u j = if n = 0 ∨ j < n then u j else 0 := by
  have hm := memℓp_of_le_mul (u := u) (c := fun j => if n = 0 ∨ j < n then u j else 0) zero_le_one
    fun j => by split_ifs <;> simp
  exact bundle_apply_of_mem hm j

theorem proj_zero (u : X) : proj 0 u = u := by ext j; simp [proj_apply]

theorem proj_idem (n : ℕ) (u : X) : proj n (proj n u) = proj n u := by
  ext j; simp only [proj_apply]; by_cases h1 : n = 0 ∨ j < n <;> simp [h1]

theorem proj_Q_comm (n : ℕ) (u : X) : proj n (Q u) = Q (proj n u) := by
  ext j; simp only [proj_apply, Q_apply]
  by_cases h1 : n = 0 ∨ j < n <;> by_cases h2 : j = 0 <;> simp [h1, h2]

theorem proj_flat (n : ℕ) (b : ℝ) : proj n (flat b) = flat b := by
  ext j
  rw [proj_apply, flat_apply]
  by_cases h2 : j = 0
  · subst h2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [hn]
  · simp [h2]

theorem norm_proj_le (n : ℕ) (u : X) : ‖proj n u‖ ≤ ‖u‖ := by
  rw [← projCLM_eq_proj]
  exact ((projCLM n).le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) (by
    unfold projCLM; exact norm_diagCLM_le _ _ _ _))

def downCLM (p : Model) (hh : 1 ≤ p.h) : X →L[ℝ] X :=
  diagCLM (fun j => (q p j ^ (((p.h : ℝ) - 1) / 2))⁻¹) 1 zero_le_one fun j => by
    have hq := q_ge_one p j
    have hexp : 0 ≤ ((p.h : ℝ) - 1) / 2 := by
      have : (1 : ℝ) ≤ p.h := by exact_mod_cast hh
      linarith
    have hge : 1 ≤ q p j ^ (((p.h : ℝ) - 1) / 2) := Real.one_le_rpow hq hexp
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hge

theorem downCLM_eq_down {p : Model} (hh : 1 ≤ p.h) (u : X) : downCLM p hh u = down p u := by
  have hm := memℓp_of_le_mul (u := u) (c := fun j => u j / q p j ^ (((p.h : ℝ) - 1) / 2)) zero_le_one
    fun j => by
      have hq := q_ge_one p j
      have hexp : 0 ≤ ((p.h : ℝ) - 1) / 2 := by
        have : (1 : ℝ) ≤ p.h := by exact_mod_cast hh
        linarith
      have hge : 1 ≤ q p j ^ (((p.h : ℝ) - 1) / 2) := Real.one_le_rpow hq hexp
      rw [abs_div, abs_of_pos (q_rpow_pos p j _), one_mul]
      exact div_le_self (abs_nonneg _) hge
  ext j
  change bundle (fun k => (q p k ^ (((p.h : ℝ) - 1) / 2))⁻¹ * u k) j =
    bundle (fun k => u k / q p k ^ (((p.h : ℝ) - 1) / 2)) j
  have hfun : (fun k => (q p k ^ (((p.h : ℝ) - 1) / 2))⁻¹ * u k) =
      fun k => u k / q p k ^ (((p.h : ℝ) - 1) / 2) := funext fun k => by ring
  rw [hfun]

theorem heat_apply (p : Model) (s : ℝ) (hs : 0 ≤ s) (u : X) (j : ℕ) :
    heat p s u j = Real.exp (-μ p j * s) * u j := by
  have hm := memℓp_of_le_mul (u := u) (c := fun j => Real.exp (-μ p j * s) * u j) zero_le_one
    fun k => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [mu_nonneg p k, hs]))
  exact bundle_apply_of_mem hm j

def heatCLM (p : Model) (s : ℝ) (hs : 0 ≤ s) : X →L[ℝ] X :=
  diagCLM (fun j => Real.exp (-μ p j * s)) 1 zero_le_one fun j => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [mu_nonneg p j, hs])

theorem heatCLM_eq_heat (p : Model) (s : ℝ) (hs : 0 ≤ s) (u : X) :
    heatCLM p s hs u = heat p s u := by
  ext j; unfold heatCLM; rw [diagCLM_apply, heat_apply p s hs]

theorem heat_zero (p : Model) (u : X) : heat p 0 u = u := by
  ext j; simp [heat_apply p 0 le_rfl]

theorem heat_add (p : Model) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : X) :
    heat p (s + t) u = heat p s (heat p t u) := by
  ext j
  rw [heat_apply p (s + t) (add_nonneg hs ht), heat_apply p s hs, heat_apply p t ht,
    ← mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem heat_proj_comm (p : Model) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (u : X) :
    heat p s (proj n u) = proj n (heat p s u) := by
  ext j; simp [heat_apply p s hs, proj_apply]

theorem heat_Q_comm (p : Model) {s : ℝ} (hs : 0 ≤ s) (u : X) :
    heat p s (Q u) = Q (heat p s u) := by
  ext j; simp [heat_apply p s hs, Q_apply]

theorem heat_flat (p : Model) {s : ℝ} (hs : 0 ≤ s) (b : ℝ) :
    heat p s (flat b) = flat b := by
  ext j
  rw [heat_apply p s hs, flat_apply]
  split_ifs with hj
  · subst hj; simp [mu_zero]
  · simp

theorem norm_heat_le (p : Model) {s : ℝ} (hs : 0 ≤ s) (u : X) : ‖heat p s u‖ ≤ ‖u‖ := by
  rw [← heatCLM_eq_heat p s hs]
  exact ((heatCLM p s hs).le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg u) (by unfold heatCLM; exact norm_diagCLM_le _ _ _ _))

theorem norm_heat_Q_le (p : Model) {s : ℝ} (hs : 0 ≤ s) (u : X) :
    ‖heat p s (Q u)‖ ≤ Real.exp (-μ p 1 * s) * ‖Q u‖ := by
  rw [show heat p s (Q u) = bundle fun j => Real.exp (-μ p j * s) * (Q u) j from rfl]
  refine norm_bundle_le_of_le_mul (Real.exp_pos _).le fun j => ?_
  by_cases hj : j = 0
  · subst hj; simp [Q_apply]
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact Real.exp_le_exp.mpr (by
      have hm1 : μ p 1 ≤ μ p j := mu_one_le (Nat.one_le_iff_ne_zero.mpr hj)
      nlinarith)

theorem norm_heat_tail_le (p : Model) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (u : X) :
    ‖heat p s (u - proj n u)‖ ≤ Real.exp (-μ p n * s) * ‖u - proj n u‖ := by
  rw [show heat p s (u - proj n u) = bundle fun j => Real.exp (-μ p j * s) * (u - proj n u) j from rfl]
  refine norm_bundle_le_of_le_mul (Real.exp_pos _).le fun j => ?_
  by_cases hj : j < n
  · have hz : (u - proj n u) j = 0 := by simp [proj_apply, hj]
    simp [hz]
  · have hge : n ≤ j := Nat.le_of_not_lt hj
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact Real.exp_le_exp.mpr (by nlinarith [mu_mono p hge, hs])

/-! ### Elementary exponential-power smoothing bound -/

/-- For any `α ≥ 0` and `x ≥ 0`, `x^α * exp(-x) ≤ (α^α) * exp(-α)` (uniform bound). -/
theorem rpow_mul_exp_neg_le {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ x ≥ (0 : ℝ), x ^ α * Real.exp (-x) ≤ C := by
  rcases hα.eq_or_lt with rfl | hpos
  · exact ⟨1, one_pos, fun x hx => by
      simp [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)]⟩
  · let C := max 1 ((α / Real.exp 1) ^ α)
    refine ⟨C, lt_of_lt_of_le one_pos (le_max_left _ _), fun x hx => ?_⟩
    rcases hx.eq_or_lt with rfl | hxpos
    · rw [Real.zero_rpow hpos.ne', zero_mul]
      exact le_trans zero_le_one (le_max_left _ _)
    · -- Use x / α ≤ exp(x / α - 1)
      have h1 : x / α ≤ Real.exp (x / α - 1) := by
        linarith [Real.add_one_le_exp (x / α - 1)]
      have h2 : (x / α) ^ α ≤ Real.exp (x - α) := by
        calc (x / α) ^ α
            ≤ (Real.exp (x / α - 1)) ^ α := Real.rpow_le_rpow (by positivity) h1 hpos.le
          _ = Real.exp ((x / α - 1) * α) := (Real.exp_mul _ _).symm
          _ = Real.exp (x - α) := by congr 1; field_simp [hpos.ne']
      have h3 : x ^ α * Real.exp (-x) ≤ (α / Real.exp 1) ^ α := by
        have hdiv : x ^ α = α ^ α * (x / α) ^ α := by
          rw [Real.div_rpow hxpos.le hpos.le]; field_simp [(Real.rpow_pos_of_pos hpos α).ne']
        rw [hdiv]
        calc α ^ α * (x / α) ^ α * Real.exp (-x)
            ≤ α ^ α * Real.exp (x - α) * Real.exp (-x) := by gcongr
          _ = α ^ α * Real.exp (-α) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ = (α / Real.exp 1) ^ α := by
              rw [Real.div_rpow hpos.le (Real.exp_pos _).le, ← Real.exp_mul,
                one_mul, Real.exp_neg, div_eq_mul_inv]
      exact h3.trans (le_max_right _ _)

theorem q_rpow_mul_exp_le {r lam : ℝ} (hr : 0 ≤ r) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ C > 0, ∀ (p : Model) (j : ℕ) (s : ℝ), 0 < s →
      q p j ^ (r / 2) * Real.exp (-μ p j * s) ≤
        C * (1 + s ^ (-(r / 2))) * Real.exp (-lam * μ p j * s) := by
  have hgam : 0 < 1 - lam := sub_pos.mpr hlam1
  obtain ⟨C0, hC0, hbd⟩ := rpow_mul_exp_neg_le (α := r / 2) (by linarith)
  let K : ℝ := (2 : ℝ) ^ (r / 2) * max 1 (C0 / (1 - lam) ^ (r / 2))
  refine ⟨K, by positivity, fun p j s hs => ?_⟩
  have hmu := mu_nonneg p j
  have hq_le : q p j ^ (r / 2) ≤ (2 : ℝ) ^ (r / 2) * (1 + μ p j ^ (r / 2)) := by
    have h1 : q p j ≤ 2 * max 1 (μ p j) := by
      unfold q
      calc 1 + μ p j ≤ max 1 (μ p j) + max 1 (μ p j) :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max 1 (μ p j) := by ring
    calc q p j ^ (r / 2)
        ≤ (2 * max 1 (μ p j)) ^ (r / 2) := Real.rpow_le_rpow (q_pos p j).le h1 (by linarith)
      _ = (2 : ℝ) ^ (r / 2) * (max 1 (μ p j)) ^ (r / 2) :=
          Real.mul_rpow (by norm_num) (le_trans zero_le_one (le_max_left _ _))
      _ ≤ (2 : ℝ) ^ (r / 2) * (1 + μ p j ^ (r / 2)) := by
          gcongr
          rcases max_cases (1 : ℝ) (μ p j) with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h, Real.one_rpow]; linarith [Real.rpow_nonneg hmu (r / 2)]
          · rw [h]; linarith
  have hsplit : Real.exp (-μ p j * s) =
      Real.exp (-(1 - lam) * μ p j * s) * Real.exp (-lam * μ p j * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hterm1 : Real.exp (-(1 - lam) * μ p j * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (1 - lam) * μ p j * s := by positivity
      linarith)
  have hterm2 : μ p j ^ (r / 2) * Real.exp (-(1 - lam) * μ p j * s) ≤
      (C0 / (1 - lam) ^ (r / 2)) * s ^ (-(r / 2)) := by
    have hx := hbd ((1 - lam) * μ p j * s) (by positivity)
    have hpow : ((1 - lam) * μ p j * s) ^ (r / 2) =
        (1 - lam) ^ (r / 2) * s ^ (r / 2) * μ p j ^ (r / 2) := by
      rw [Real.mul_rpow (by positivity) hs.le, Real.mul_rpow hgam.le hmu]; ring
    rw [hpow] at hx
    have hpos_d : 0 < (1 - lam) ^ (r / 2) * s ^ (r / 2) := by positivity
    have hmul : μ p j ^ (r / 2) * Real.exp (-(1 - lam) * μ p j * s) ≤
        C0 / ((1 - lam) ^ (r / 2) * s ^ (r / 2)) := by
      rw [le_div_iff₀ hpos_d]
      calc μ p j ^ (r / 2) * Real.exp (-(1 - lam) * μ p j * s) * ((1 - lam) ^ (r / 2) * s ^ (r / 2))
          = (1 - lam) ^ (r / 2) * s ^ (r / 2) * μ p j ^ (r / 2) *
              Real.exp (-((1 - lam) * μ p j * s)) := by ring
        _ ≤ C0 := hx
    refine hmul.trans_eq ?_
    rw [Real.rpow_neg hs.le, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  rw [hsplit]
  calc q p j ^ (r / 2) * (Real.exp (-(1 - lam) * μ p j * s) * Real.exp (-lam * μ p j * s))
      ≤ ((2 : ℝ) ^ (r / 2) * (1 + μ p j ^ (r / 2))) *
          Real.exp (-(1 - lam) * μ p j * s) * Real.exp (-lam * μ p j * s) := by
          have : 0 ≤ Real.exp (-(1 - lam) * μ p j * s) * Real.exp (-lam * μ p j * s) := by positivity
          nlinarith [hq_le, this]
    _ = (2 : ℝ) ^ (r / 2) * (Real.exp (-(1 - lam) * μ p j * s) +
          μ p j ^ (r / 2) * Real.exp (-(1 - lam) * μ p j * s)) * Real.exp (-lam * μ p j * s) := by
          ring
    _ ≤ (2 : ℝ) ^ (r / 2) * (1 + (C0 / (1 - lam) ^ (r / 2)) * s ^ (-(r / 2))) *
          Real.exp (-lam * μ p j * s) := by
          gcongr
    _ ≤ K * (1 + s ^ (-(r / 2))) * Real.exp (-lam * μ p j * s) := by
          simp only [K]
          have h1 : 1 ≤ max 1 (C0 / (1 - lam) ^ (r / 2)) := le_max_left _ _
          have h2 : C0 / (1 - lam) ^ (r / 2) ≤ max 1 (C0 / (1 - lam) ^ (r / 2)) := le_max_right _ _
          have hs_nn : 0 ≤ s ^ (-(r / 2)) := Real.rpow_nonneg hs.le _
          have hfac : 1 + C0 / (1 - lam) ^ (r / 2) * s ^ (-(r / 2)) ≤
              max 1 (C0 / (1 - lam) ^ (r / 2)) * (1 + s ^ (-(r / 2))) := by
            have := mul_le_mul_of_nonneg_right h2 hs_nn
            linarith
          have hexp : 0 ≤ Real.exp (-lam * μ p j * s) := (Real.exp_pos _).le
          have h2p : 0 ≤ (2 : ℝ) ^ (r / 2) := by positivity
          have hmul1 : (2 : ℝ) ^ (r / 2) * (1 + C0 / (1 - lam) ^ (r / 2) * s ^ (-(r / 2))) ≤
              (2 : ℝ) ^ (r / 2) * (max 1 (C0 / (1 - lam) ^ (r / 2)) * (1 + s ^ (-(r / 2)))) :=
            mul_le_mul_of_nonneg_left hfac h2p
          rw [← mul_assoc] at hmul1
          exact mul_le_mul_of_nonneg_right hmul1 hexp

/-! ### Weighted spectral Sobolev spaces `Xs p s` (`s : ℝ`) -/

/-- The weighted spectral Sobolev space `X^s`, stored isometrically as `ℓ²(ℕ)`.
Its `j`-th coordinate stores `q_j^(s/2)` times the physical cosine coefficient. -/
abbrev Xs (p : Model) (s : ℝ) := X

/-- Physical cosine coefficient of an element of `X^s`. -/
def coefS (p : Model) (s : ℝ) (u : X) (j : ℕ) : ℝ :=
  u j / (q p j ^ (s / 2))

/-- Bundle physical cosine coefficients into `X^s`. -/
def ofCoefS (p : Model) (s : ℝ) (c : ℕ → ℝ) : X :=
  bundle fun j => q p j ^ (s / 2) * c j

/-- Continuous linear map shifting `X^{s₁}` into `X^{s₂}` when `s₂ ≤ s₁`. -/
def shiftCLM (p : Model) {s₁ s₂ : ℝ} (h : s₂ ≤ s₁) : X →L[ℝ] X :=
  diagCLM (fun j => q p j ^ ((s₂ - s₁) / 2)) 1 zero_le_one fun j => by
    rw [abs_of_pos (q_rpow_pos p j _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (q_ge_one p j) (by linarith)

theorem coefS_shiftCLM (p : Model) {s₁ s₂ : ℝ} (h : s₂ ≤ s₁) (u : X) (j : ℕ) :
    coefS p s₂ (shiftCLM p h u) j = coefS p s₁ u j := by
  simp only [coefS, shiftCLM, diagCLM_apply]
  have hq := q_pos p j
  have hpow : q p j ^ ((s₂ - s₁) / 2) * q p j ^ (s₁ / 2) = q p j ^ (s₂ / 2) := by
    rw [← Real.rpow_add hq]; congr 1; ring
  field_simp [(q_rpow_pos p j (s₂ / 2)).ne', (q_rpow_pos p j (s₁ / 2)).ne']
  rw [← hpow]; ring

theorem norm_shiftCLM_le (p : Model) {s₁ s₂ : ℝ} (h : s₂ ≤ s₁) (u : X) :
    ‖shiftCLM p h u‖ ≤ ‖u‖ :=
  ((shiftCLM p h).le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) (by
    unfold shiftCLM; exact norm_diagCLM_le _ _ _ _))

theorem norm_tail_shift_le (p : Model) {s₁ s₂ : ℝ} (h : s₂ ≤ s₁) (n : ℕ) (hn : 0 < n) (u : X) :
    ‖shiftCLM p h (u - proj n u)‖ ≤ q p n ^ ((s₂ - s₁) / 2) * ‖u - proj n u‖ := by
  change ‖bundle fun j => q p j ^ ((s₂ - s₁) / 2) * (u - proj n u) j‖ ≤ _
  refine norm_bundle_le_of_le_mul (q_rpow_pos p n _).le fun j => ?_
  by_cases hj : j < n
  · simp [proj_apply, hj]
  · have hge : n ≤ j := Nat.le_of_not_lt hj
    rw [abs_mul, abs_of_pos (q_rpow_pos p j _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact Real.rpow_le_rpow_of_nonpos (q_pos p n) (q_mono p hge) (by linarith)

/-- Spectral norm of `u : X` in `X^s` (equal to `‖u‖` for `s = 1`, `spatial p 0 u` for `s = 0`). -/
def normS (p : Model) (s : ℝ) (u : X) : ℝ :=
  Real.sqrt (∑' j : ℕ, q p j ^ (s - 1) * (u j) ^ 2)

theorem normS_one (p : Model) (u : X) : normS p 1 u = ‖u‖ := by
  simp only [normS, sub_self, Real.rpow_zero, one_mul, ← norm_sq_eq_tsum, Real.sqrt_sq (norm_nonneg u)]

theorem normS_zero (p : Model) (u : X) : normS p 0 u = spatial p 0 u := by
  simp only [normS, spatial, ↓reduceIte, zero_sub, coef]
  congr 1; refine tsum_congr fun j => ?_
  rw [Real.rpow_neg_one, div_pow, Real.sq_sqrt (q_pos p j).le, div_eq_inv_mul]

/-- Spectral interpolation inequality: for `m₁ ≤ m ≤ m₂` with `m = θ m₁ + (1 - θ) m₂`. -/
theorem norm_interp {p : Model} {u : X} {m₁ m₂ θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hs₁ : Summable fun j => q p j ^ (m₁ - 1) * (u j) ^ 2)
    (hs₂ : Summable fun j => q p j ^ (m₂ - 1) * (u j) ^ 2) :
    let m := θ * m₁ + (1 - θ) * m₂
    Summable (fun j => q p j ^ (m - 1) * (u j) ^ 2) ∧
    normS p m u ≤ (normS p m₁ u) ^ θ * (normS p m₂ u) ^ (1 - θ) := by
  intro m
  rcases hθ0.eq_or_lt with rfl | hθpos
  · simp [m, hs₂]
  rcases hθ1.eq_or_lt with rfl | hθlt
  · simp [m, hs₁]
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθlt
  have hterm : ∀ j, q p j ^ (m - 1) * (u j) ^ 2 =
      (q p j ^ (m₁ - 1) * (u j) ^ 2) ^ θ * (q p j ^ (m₂ - 1) * (u j) ^ 2) ^ (1 - θ) := by
    intro j
    have hq := q_pos p j
    have hu := sq_nonneg (u j)
    rw [Real.mul_rpow (q_rpow_pos p j (m₁ - 1)).le hu,
      Real.mul_rpow (q_rpow_pos p j (m₂ - 1)).le hu,
      ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le]
    have h1 : (u j ^ 2) ^ θ * (u j ^ 2) ^ (1 - θ) = (u j) ^ 2 := by
      rw [← Real.rpow_add' hu (by linarith : θ + (1 - θ) ≠ 0), add_sub_cancel, Real.rpow_one]
    have h2 : q p j ^ ((m₁ - 1) * θ) * q p j ^ ((m₂ - 1) * (1 - θ)) = q p j ^ (m - 1) := by
      rw [← Real.rpow_add hq]; congr 1; simp only [m]; ring
    calc q p j ^ (m - 1) * (u j) ^ 2
        = (q p j ^ ((m₁ - 1) * θ) * q p j ^ ((m₂ - 1) * (1 - θ))) *
            ((u j ^ 2) ^ θ * (u j ^ 2) ^ (1 - θ)) := by rw [h1, h2]
      _ = _ := by ring
  have h_nn1 : ∀ j, 0 ≤ q p j ^ (m₁ - 1) * (u j) ^ 2 := fun j =>
    mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _)
  have h_nn2 : ∀ j, 0 ≤ q p j ^ (m₂ - 1) * (u j) ^ 2 := fun j =>
    mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _)
  have hsum : Summable (fun j => q p j ^ (m - 1) * (u j) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _))
      (fun j => ?_) ((hs₁.mul_left θ).add (hs₂.mul_left (1 - θ)))
    rw [hterm j]
    exact Real.geom_mean_le_arith_mean2_weighted hθ0 h1θ.le (h_nn1 j) (h_nn2 j) (by ring)
  refine ⟨hsum, ?_⟩
  -- Weighted Hölder via weighted AM-GM after normalizing A, B
  set A := ∑' j, q p j ^ (m₁ - 1) * (u j) ^ 2
  set B := ∑' j, q p j ^ (m₂ - 1) * (u j) ^ 2
  have hA : 0 ≤ A := tsum_nonneg h_nn1
  have hB : 0 ≤ B := tsum_nonneg h_nn2
  have hmain : ∑' j, q p j ^ (m - 1) * (u j) ^ 2 ≤ A ^ θ * B ^ (1 - θ) := by
    by_cases hA0 : A = 0
    · have hz : ∀ j, q p j ^ (m₁ - 1) * (u j) ^ 2 = 0 := fun j =>
        le_antisymm (hA0 ▸ hs₁.le_tsum j fun k _ => h_nn1 k) (h_nn1 j)
      have hz' : ∀ j, q p j ^ (m - 1) * (u j) ^ 2 = 0 := fun j => by
        rw [hterm j, hz j, Real.zero_rpow hθpos.ne', zero_mul]
      simp [hA0, hz', Real.zero_rpow hθpos.ne']
    by_cases hB0 : B = 0
    · have hz : ∀ j, q p j ^ (m₂ - 1) * (u j) ^ 2 = 0 := fun j =>
        le_antisymm (hB0 ▸ hs₂.le_tsum j fun k _ => h_nn2 k) (h_nn2 j)
      have hz' : ∀ j, q p j ^ (m - 1) * (u j) ^ 2 = 0 := fun j => by
        rw [hterm j, hz j, Real.zero_rpow h1θ.ne', mul_zero]
      simp [hB0, hz', Real.zero_rpow h1θ.ne']
    have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hle : ∑' j, (q p j ^ (m - 1) * (u j) ^ 2) / (A ^ θ * B ^ (1 - θ)) ≤ 1 := by
      calc ∑' j, (q p j ^ (m - 1) * (u j) ^ 2) / (A ^ θ * B ^ (1 - θ))
          ≤ ∑' j, (θ * (q p j ^ (m₁ - 1) * (u j) ^ 2 / A) +
              (1 - θ) * (q p j ^ (m₂ - 1) * (u j) ^ 2 / B)) := by
            refine Summable.tsum_le_tsum (fun j => ?_)
              (hsum.div_const _) (((hs₁.div_const A).mul_left θ).add ((hs₂.div_const B).mul_left (1 - θ)))
            have heq : (q p j ^ (m - 1) * (u j) ^ 2) / (A ^ θ * B ^ (1 - θ)) =
                (q p j ^ (m₁ - 1) * (u j) ^ 2 / A) ^ θ * (q p j ^ (m₂ - 1) * (u j) ^ 2 / B) ^ (1 - θ) := by
              rw [hterm j, Real.div_rpow (h_nn1 j) hAp.le, Real.div_rpow (h_nn2 j) hBp.le]
              ring
            rw [heq]
            exact Real.geom_mean_le_arith_mean2_weighted hθ0 h1θ.le
              (div_nonneg (h_nn1 j) hAp.le) (div_nonneg (h_nn2 j) hBp.le) (by ring)
        _ = θ * (∑' j, q p j ^ (m₁ - 1) * (u j) ^ 2) / A +
              (1 - θ) * (∑' j, q p j ^ (m₂ - 1) * (u j) ^ 2) / B := by
            rw [Summable.tsum_add ((hs₁.div_const A).mul_left θ) ((hs₂.div_const B).mul_left (1 - θ)),
              tsum_mul_left, tsum_mul_left, tsum_div_const, tsum_div_const]
            ring
        _ = 1 := by change θ * A / A + (1 - θ) * B / B = 1; field_simp [hA0, hB0]; ring
    rw [tsum_div_const, div_le_one (by positivity)] at hle
    exact hle
  unfold normS
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hA, ← Real.rpow_mul hB,
    show (1 / 2 : ℝ) * θ = θ * (1 / 2) by ring,
    show (1 / 2 : ℝ) * (1 - θ) = (1 - θ) * (1 / 2) by ring,
    Real.rpow_mul hA, Real.rpow_mul hB,
    ← Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)]
  exact Real.rpow_le_rpow (tsum_nonneg fun j => mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _))
    hmain (by norm_num)

/-! ### Full heat semigroup smoothing estimates (3.1) -/

theorem heat_smooth_Q_rpow {r lam : ℝ} (hr : 0 ≤ r) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ C > 0, ∀ (p : Model) (s : ℝ), 0 < s → ∀ u : X,
      ‖heat p s (Q u)‖ ≤ C * (1 + s ^ (-(r / 2))) * Real.exp (-lam * μ p 1 * s) * ‖Q u‖ := by
  obtain ⟨C, hC, hbd⟩ := q_rpow_mul_exp_le hr hlam0 hlam1
  refine ⟨C, hC, fun p s hs u => ?_⟩
  rw [show heat p s (Q u) = bundle fun j => Real.exp (-μ p j * s) * Q u j from rfl]
  refine norm_bundle_le_of_le_mul (by positivity) fun j => ?_
  by_cases hj : j = 0
  · subst hj; simp [Q_apply]
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 := hbd p j s hs
    have hq1 : 1 ≤ q p j ^ (r / 2) := Real.one_le_rpow (q_ge_one p j) (by linarith)
    have hmu := mu_one_le (p := p) (Nat.one_le_iff_ne_zero.mpr hj)
    have hexp : Real.exp (-lam * μ p j * s) ≤ Real.exp (-lam * μ p 1 * s) :=
      Real.exp_le_exp.mpr (by
        have hls : 0 ≤ lam * s := by positivity
        nlinarith)
    calc Real.exp (-μ p j * s)
        ≤ q p j ^ (r / 2) * Real.exp (-μ p j * s) := le_mul_of_one_le_left (Real.exp_pos _).le hq1
      _ ≤ C * (1 + s ^ (-(r / 2))) * Real.exp (-lam * μ p j * s) := h1
      _ ≤ C * (1 + s ^ (-(r / 2))) * Real.exp (-lam * μ p 1 * s) := by gcongr

/-- Heat smoothing `(3.1)(1)`: `X^{s₁} → X^{s₂}` with `r = s₂ - s₁ ≥ 0` on `Q`. -/
theorem heat_smooth_Q_shift {r lam : ℝ} (hr : 0 ≤ r) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ C > 0, ∀ (p : Model) (j : ℝ) (s : ℝ), 0 < s → ∀ u : X,
      let v := bundle fun k => q p k ^ (r / 2) * Real.exp (-μ p k * s) * Q u k
      ‖v‖ ≤ C * (1 + s ^ (-(r / 2))) * Real.exp (-lam * μ p 1 * s) * ‖Q u‖ := by
  obtain ⟨C, hC, hbd⟩ := q_rpow_mul_exp_le hr hlam0 hlam1
  refine ⟨C, hC, fun p _ s hs u => ?_⟩
  refine norm_bundle_le_of_le_mul (by positivity) fun k => ?_
  by_cases hk : k = 0
  · subst hk; simp [Q_apply]
  · rw [abs_mul, abs_of_pos (mul_pos (q_rpow_pos p k _) (Real.exp_pos _))]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hmu := mu_one_le (p := p) (Nat.one_le_iff_ne_zero.mpr hk)
    have hexp : Real.exp (-lam * μ p k * s) ≤ Real.exp (-lam * μ p 1 * s) :=
      Real.exp_le_exp.mpr (by
        have hls : 0 ≤ lam * s := by positivity
        nlinarith)
    exact (hbd p k s hs).trans (by gcongr)

/-- Heat smoothing `(3.1)(1)` including mode 0 (no exponential decay factor). -/
theorem heat_smooth_all_shift {r : ℝ} (hr : 0 ≤ r) :
    ∃ C > 0, ∀ (p : Model) (s : ℝ), 0 < s → ∀ u : X,
      ‖bundle fun k => q p k ^ (r / 2) * Real.exp (-μ p k * s) * u k‖ ≤
        C * (1 + s ^ (-(r / 2))) * ‖u‖ := by
  obtain ⟨C, hC, hbd⟩ := q_rpow_mul_exp_le hr (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨C, hC, fun p s hs u => ?_⟩
  refine norm_bundle_le_of_le_mul (by positivity) fun k => ?_
  rw [abs_mul, abs_of_pos (mul_pos (q_rpow_pos p k _) (Real.exp_pos _))]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hexp : Real.exp (-(1 / 2 : ℝ) * μ p k * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (1 / 2 : ℝ) * μ p k * s := mul_nonneg (mul_nonneg (by norm_num) (mu_nonneg p k)) hs.le
      linarith)
  have h1 := hbd p k s hs
  have h2 : C * (1 + s ^ (-(r / 2))) * Real.exp (-(1 / 2 : ℝ) * μ p k * s) ≤
      C * (1 + s ^ (-(r / 2))) :=
    mul_le_of_le_one_right (mul_nonneg hC.le (add_nonneg zero_le_one (Real.rpow_nonneg hs.le _))) hexp
  exact h1.trans h2

/-- `(3.1)(3)`: `‖(e^{sΔ} - I) u‖ ≤ √s * ‖u‖_{X^{2}}` (here `u` weighted by `q^{1/2}`). -/
theorem norm_heat_sub_self_le (p : Model) {s : ℝ} (hs : 0 ≤ s) (u : X)
    (h1 : Memℓp (fun k => q p k ^ (1 / 2 : ℝ) * u k) 2) :
    ‖heat p s u - u‖ ≤ Real.sqrt s * ‖bundle fun k => q p k ^ (1 / 2 : ℝ) * u k‖ := by
  have heq : heat p s u - u = bundle fun k =>
      ((Real.exp (-μ p k * s) - 1) / q p k ^ (1 / 2 : ℝ)) * (q p k ^ (1 / 2 : ℝ) * u k) := by
    have hm : Memℓp (fun k => ((Real.exp (-μ p k * s) - 1) / q p k ^ (1 / 2 : ℝ)) *
        (q p k ^ (1 / 2 : ℝ) * u k)) 2 := by
      have : (fun k => ((Real.exp (-μ p k * s) - 1) / q p k ^ (1 / 2 : ℝ)) *
          (q p k ^ (1 / 2 : ℝ) * u k)) = fun k => heat p s u k - u k := by
        ext k
        rw [heat_apply p s hs, ← mul_assoc, div_mul_cancel₀ _ (q_rpow_pos p k _).ne']
        ring
      rw [this]; exact lp.memℓp (heat p s u - u)
    ext k
    rw [bundle_apply_of_mem hm, lp.coeFn_sub, Pi.sub_apply, heat_apply p s hs,
      ← mul_assoc, div_mul_cancel₀ _ (q_rpow_pos p k _).ne']
    ring
  rw [heq]
  refine norm_bundle_le_of_le_mul (Real.sqrt_nonneg s) fun k => ?_
  rw [bundle_apply_of_mem h1, abs_mul, abs_div, abs_of_pos (q_rpow_pos p k _)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hx : 0 ≤ μ p k * s := mul_nonneg (mu_nonneg p k) hs
  have h1e : |Real.exp (-μ p k * s) - 1| = 1 - Real.exp (-(μ p k * s)) := by
    rw [show -μ p k * s = -(μ p k * s) by ring, abs_of_nonpos]
    · ring
    · linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]
  rw [h1e, ← Real.sqrt_eq_rpow, div_le_iff₀ (Real.sqrt_pos_of_pos (q_pos p k))]
  have hsq : (1 - Real.exp (-(μ p k * s))) ^ 2 ≤ μ p k * s := by
    have ha : 0 ≤ 1 - Real.exp (-(μ p k * s)) := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]
    have hb : 1 - Real.exp (-(μ p k * s)) ≤ 1 := by linarith [Real.exp_pos (-(μ p k * s))]
    have hc : 1 - Real.exp (-(μ p k * s)) ≤ μ p k * s := by
      linarith [Real.add_one_le_exp (-(μ p k * s))]
    nlinarith
  have hq : μ p k * s ≤ s * q p k := by
    unfold q
    have : μ p k * s ≤ (1 + μ p k) * s := mul_le_mul_of_nonneg_right (by linarith) hs
    linarith
  have hsq_le : (1 - Real.exp (-(μ p k * s))) ^ 2 ≤ (Real.sqrt s * Real.sqrt (q p k)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (q_pos p k).le]
    exact hsq.trans hq
  have hnn_lhs : 0 ≤ 1 - Real.exp (-(μ p k * s)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  have hnn_rhs : 0 ≤ Real.sqrt s * Real.sqrt (q p k) := by positivity
  nlinarith [hsq_le, hnn_lhs, hnn_rhs]

/-- `‖Δ e^{sΔ} u‖ ≤ 1 / s * ‖u‖` for `s > 0` (used in Lemma 4.2 Step 2). -/
theorem norm_mu_heat_le (p : Model) {s : ℝ} (hs : 0 < s) (u : X) :
    ‖bundle fun k => μ p k * Real.exp (-μ p k * s) * u k‖ ≤ s⁻¹ * ‖u‖ := by
  refine norm_bundle_le_of_le_mul (inv_nonneg.mpr hs.le) fun k => ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg (mu_nonneg p k) (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 : μ p k * s ≤ Real.exp (μ p k * s) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have h2 : μ p k * s * Real.exp (-(μ p k * s)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h1
  rw [show -μ p k * s = -(μ p k * s) by ring]
  have : μ p k * Real.exp (-(μ p k * s)) = s⁻¹ * (μ p k * s * Real.exp (-(μ p k * s))) := by
    field_simp [hs.ne']
  rw [this]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hs.le) h2

/-- Strong continuity of `s ↦ heat p s u` on `Ici 0`. -/
theorem continuousOn_heat (p : Model) (u : X) : ContinuousOn (fun s => heat p s u) (Ici 0) := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- Truncate to finitely many modes using `summable_sq u`
  have hsum := summable_sq u
  have htend : Tendsto (fun N : ℕ => ∑' k : ℕ, (u (k + N)) ^ 2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_sum_nat_add (fun k => (u k) ^ 2)
  obtain ⟨N₀, hN₀⟩ := (htend.eventually_lt_const (show (0 : ℝ) < (ε / 4) ^ 2 by positivity)).exists
  let N := N₀ + 1
  have hN : ∑' k : ℕ, (u (k + N)) ^ 2 < (ε / 4) ^ 2 := by
    refine lt_of_le_of_lt ?_ hN₀
    have hsA : Summable fun k : ℕ => (u (k + N₀)) ^ 2 := (summable_nat_add_iff N₀).mpr hsum
    have hsplit : ∑' k : ℕ, (u (k + N₀)) ^ 2 = (u N₀) ^ 2 + ∑' k : ℕ, (u (k + N)) ^ 2 := by
      have := hsA.tsum_eq_zero_add
      rw [zero_add] at this
      rw [this]; congr 1; refine tsum_congr fun k => ?_
      exact congrArg (fun m => (u m) ^ 2) (show k + 1 + N₀ = k + N by show k + 1 + N₀ = k + (N₀ + 1); omega)
    linarith [sq_nonneg (u N₀)]
  have htail_le : ∀ t ≥ (0 : ℝ), ‖heat p t u - proj N (heat p t u)‖ < ε / 4 := by
    intro t ht
    have hsq : ‖heat p t u - proj N (heat p t u)‖ ^ 2 ≤ ∑' k : ℕ, (u (k + N)) ^ 2 := by
      rw [norm_sq_eq_tsum]
      have hs1 : Summable fun k : ℕ => ((heat p t u - proj N (heat p t u)) k) ^ 2 :=
        summable_sq _
      have hs2 : Summable fun k : ℕ => (u (k + N)) ^ 2 :=
        (summable_nat_add_iff N).mpr hsum
      rw [← hs1.sum_add_tsum_nat_add N]
      have hfin : ∑ i ∈ Finset.range N, ((heat p t u - proj N (heat p t u)) i) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp [proj_apply, Finset.mem_range.mp hi]
      rw [hfin, zero_add]
      refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff N).mpr hs1) hs2
      have hge : ¬ (N = 0 ∨ k + N < N) := by
        change ¬ (N₀ + 1 = 0 ∨ k + (N₀ + 1) < N₀ + 1); omega
      simp only [lp.coeFn_sub, Pi.sub_apply, proj_apply, hge, ↓reduceIte, sub_zero, heat_apply p t ht]
      rw [mul_pow]
      have he : Real.exp (-μ p (k + N) * t) ^ 2 ≤ 1 := by
        have := Real.exp_le_one_iff.mpr (by nlinarith [mu_nonneg p (k + N), ht] : -μ p (k + N) * t ≤ 0)
        nlinarith [Real.exp_pos (-μ p (k + N) * t)]
      nlinarith [sq_nonneg (u (k + N))]
    have hlt : ‖heat p t u - proj N (heat p t u)‖ ^ 2 < (ε / 4) ^ 2 := lt_of_le_of_lt hsq hN
    nlinarith [norm_nonneg (heat p t u - proj N (heat p t u)), hε]
  -- Continuity on the finite projection `proj N (heat p · u)`
  have hfin_cont : Continuous fun t : ℝ =>
      ∑ i ∈ Finset.range N, (Real.exp (-μ p i * t) - Real.exp (-μ p i * s)) ^ 2 * (u i) ^ 2 := by
    fun_prop
  have hfin_zero : ∑ i ∈ Finset.range N, (Real.exp (-μ p i * s) - Real.exp (-μ p i * s)) ^ 2 * (u i) ^ 2 = 0 := by
    simp
  have hnhds := (hfin_cont.tendsto s).eventually_lt_const (by rw [hfin_zero]; positivity : _ < (ε / 2) ^ 2)
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.eventually_nhds_iff.mp hnhds
  refine ⟨δ, hδ, fun t ht hdist => ?_⟩
  have h1 : ‖proj N (heat p t u) - proj N (heat p s u)‖ < ε / 2 := by
    have hsq : ‖proj N (heat p t u) - proj N (heat p s u)‖ ^ 2 =
        ∑ i ∈ Finset.range N, (Real.exp (-μ p i * t) - Real.exp (-μ p i * s)) ^ 2 * (u i) ^ 2 := by
      rw [norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range N)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp [proj_apply, Finset.mem_range.mp hi, heat_apply p t ht, heat_apply p s hs]; ring
      · intro i hi
        simp only [Finset.mem_range, not_lt] at hi
        have hN_ne : N ≠ 0 := Nat.succ_ne_zero N₀
        simp [proj_apply, hN_ne, show ¬ i < N by omega]
    have hlt := hδ_bd hdist
    rw [← hsq] at hlt
    nlinarith [norm_nonneg (proj N (heat p t u) - proj N (heat p s u)), hε]
  rw [dist_eq_norm]
  calc ‖heat p t u - heat p s u‖
      = ‖(heat p t u - proj N (heat p t u)) + (proj N (heat p t u) - proj N (heat p s u)) -
          (heat p s u - proj N (heat p s u))‖ := by abel_nf
    _ ≤ ‖(heat p t u - proj N (heat p t u)) + (proj N (heat p t u) - proj N (heat p s u))‖ +
          ‖heat p s u - proj N (heat p s u)‖ := norm_sub_le _ _
    _ ≤ ‖heat p t u - proj N (heat p t u)‖ + ‖proj N (heat p t u) - proj N (heat p s u)‖ +
          ‖heat p s u - proj N (heat p s u)‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith [htail_le t ht, h1, htail_le s hs]
    _ = ε := by ring

/-! ### Cosine mode bounds and product law -/

theorem mode_zero (p : Model) (x : ℝ) : mode p 0 x = 1 := by simp [mode]

theorem mode_abs_le (p : Model) (j : ℕ) (x : ℝ) : |mode p j x| ≤ Real.sqrt 2 := by
  unfold mode
  split_ifs
  · rw [abs_one]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)

theorem mode_mul (p : Model) (m n : ℕ) (x : ℝ) :
    mode p m x * mode p n x =
      if m = 0 then mode p n x
      else if n = 0 then mode p m x
      else if m = n then 1 + mode p (2 * m) x / Real.sqrt 2
      else (mode p (m + n) x + mode p (if m ≤ n then n - m else m - n) x) / Real.sqrt 2 := by
  by_cases hm : m = 0
  · subst hm; simp [mode]
  by_cases hn : n = 0
  · subst hn; simp [mode, hm]
  simp only [hm, hn, ↓reduceIte]
  have hcos : ∀ a b : ℝ, 2 * Real.cos a * Real.cos b = Real.cos (a + b) + Real.cos (a - b) := by
    intro a b
    rw [Real.cos_add, Real.cos_sub]; ring
  set θ := Real.pi * (x + p.L / 2) / p.L
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, mode, hm, Nat.mul_eq_zero, OfNat.ofNat_ne_zero, or_false]
    have h2 := hcos ((m : ℝ) * θ) ((m : ℝ) * θ)
    rw [sub_self, Real.cos_zero, show (m : ℝ) * θ + (m : ℝ) * θ = (2 * m : ℕ) * θ by push_cast; ring] at h2
    have hm_eq : ∀ k : ℕ, (k : ℝ) * Real.pi * (x + p.L / 2) / p.L = (k : ℝ) * θ := fun k => by
      simp only [θ]; ring
    rw [hm_eq m, hm_eq (2 * m)]
    field_simp [hs2_ne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      show θ * ((2 * m : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) * θ by ring]
    linarith [h2]
  · simp only [hmn, ↓reduceIte]
    have hm_eq : ∀ k : ℕ, (k : ℝ) * Real.pi * (x + p.L / 2) / p.L = (k : ℝ) * θ := fun k => by
      simp only [θ]; ring
    have hne_add : m + n ≠ 0 := by omega
    have hne_sub : (if m ≤ n then n - m else m - n) ≠ 0 := by split_ifs <;> omega
    simp only [mode, hm, hn, hne_add, hne_sub, ↓reduceIte, hm_eq]
    have h2 := hcos ((m : ℝ) * θ) ((n : ℝ) * θ)
    have hdiff : Real.cos ((m : ℝ) * θ - (n : ℝ) * θ) =
        Real.cos (((if m ≤ n then n - m else m - n : ℕ) : ℝ) * θ) := by
      split_ifs with hle
      · rw [Nat.cast_sub hle, sub_mul, ← Real.cos_neg]; congr 1; ring
      · push Not at hle; rw [Nat.cast_sub hle.le, sub_mul]
    rw [hdiff, show (m : ℝ) * θ + (n : ℝ) * θ = ((m + n : ℕ) : ℝ) * θ by push_cast; ring] at h2
    field_simp [hs2_ne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      show θ * (n : ℝ) = (n : ℝ) * θ by ring,
      show θ * ((m + n : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) * θ by ring,
      show θ * ((if m ≤ n then n - m else m - n : ℕ) : ℝ) =
        ((if m ≤ n then n - m else m - n : ℕ) : ℝ) * θ by ring]
    linarith [h2]

/-- Uniform `L^∞` Sobolev embedding bound on `value p u x`. -/
theorem summable_abs_coef {p : Model} (hL : 0 < p.L) (u : X) :
    Summable fun j : ℕ => |coef p u j| := by
  have h1 := summable_sq u
  have h2 := summable_inv_q hL
  refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_)
    ((h1.add h2).mul_left (1 / 2))
  unfold coef
  rw [abs_div, abs_of_pos (Real.sqrt_pos_of_pos (q_pos p j))]
  have hsq : (|u j| - (Real.sqrt (q p j))⁻¹) ^ 2 ≥ 0 := sq_nonneg _
  rw [div_eq_mul_inv]
  have hinv_sq : ((Real.sqrt (q p j))⁻¹) ^ 2 = (q p j)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (q_pos p j).le]
  nlinarith [sq_abs (u j), hinv_sq]

theorem value_abs_le {p : Model} (hL : 0 < p.L) (u : X) (x : ℝ) :
    |value p u x| ≤ Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖u‖ := by
  have hcs : ∑' j : ℕ, |coef p u j| ≤ Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖u‖ := by
    set A := ∑' j : ℕ, (q p j)⁻¹
    set B := ∑' j : ℕ, (u j) ^ 2
    have hA : 0 ≤ A := tsum_nonneg fun j => inv_nonneg.mpr (q_pos p j).le
    have hB : 0 ≤ B := tsum_nonneg fun j => sq_nonneg _
    have h1 := summable_inv_q hL
    have h2 := summable_sq u
    by_cases hA0 : A = 0
    · exfalso
      have : (q p 0)⁻¹ ≤ A := h1.le_tsum 0 fun k _ => inv_nonneg.mpr (q_pos p k).le
      linarith [inv_pos.mpr (q_pos p 0)]
    by_cases hB0 : B = 0
    · have hu0 : ∀ j, u j = 0 := fun j =>
        sq_eq_zero_iff.mp (le_antisymm (hB0 ▸ h2.le_tsum j fun k _ => sq_nonneg _) (sq_nonneg _))
      have : ∑' j : ℕ, |coef p u j| = 0 := by simp [coef, hu0]
      rw [this]; positivity
    have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hsum := summable_abs_coef hL u
    have hdiv : (∑' j : ℕ, |coef p u j|) / (Real.sqrt A * Real.sqrt B) ≤ 1 := by
      rw [← tsum_div_const]
      calc ∑' j : ℕ, |coef p u j| / (Real.sqrt A * Real.sqrt B)
          ≤ ∑' j : ℕ, (1 / 2 : ℝ) * ((q p j)⁻¹ / A + (u j) ^ 2 / B) := by
            refine Summable.tsum_le_tsum (fun j => ?_) (hsum.div_const _)
              (((h1.div_const A).add (h2.div_const B)).mul_left (1 / 2))
            unfold coef
            rw [abs_div, abs_of_pos (Real.sqrt_pos_of_pos (q_pos p j))]
            set a := (Real.sqrt (q p j) * Real.sqrt A)⁻¹
            set b := |u j| / Real.sqrt B
            have ha_sq : a ^ 2 = (q p j)⁻¹ / A := by
              simp only [a, inv_pow, mul_pow, Real.sq_sqrt (q_pos p j).le, Real.sq_sqrt hA]
              ring
            have hb_sq : b ^ 2 = (u j) ^ 2 / B := by
              simp only [b, div_pow, sq_abs, Real.sq_sqrt hB]
            have hab : a * b = |u j| / Real.sqrt (q p j) / (Real.sqrt A * Real.sqrt B) := by
              simp only [a, b, div_eq_mul_inv, mul_inv]; ring
            nlinarith [sq_nonneg (a - b), ha_sq, hb_sq, hab]
        _ = (1 / 2 : ℝ) * (A / A + B / B) := by
            rw [tsum_mul_left, Summable.tsum_add (h1.div_const A) (h2.div_const B),
              tsum_div_const, tsum_div_const]
        _ = 1 := by field_simp [hA0, hB0]; ring
    rw [div_le_one (by positivity)] at hdiv
    have hBn : Real.sqrt B = ‖u‖ := by
      change Real.sqrt (∑' j : ℕ, (u j) ^ 2) = ‖u‖
      rw [← norm_sq_eq_tsum, Real.sqrt_sq (norm_nonneg u)]
    simpa [hBn] using hdiv
  have hsum_term : Summable fun j : ℕ => ‖coef p u j * mode p j x‖ := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
      ((summable_abs_coef hL u).mul_left (Real.sqrt 2))
    rw [Real.norm_eq_abs, abs_mul]
    calc |coef p u j| * |mode p j x|
        ≤ |coef p u j| * Real.sqrt 2 := mul_le_mul_of_nonneg_left (mode_abs_le p j x) (abs_nonneg _)
      _ = Real.sqrt 2 * |coef p u j| := mul_comm _ _
  calc |value p u x|
      = ‖∑' j : ℕ, coef p u j * mode p j x‖ := rfl
    _ ≤ ∑' j : ℕ, ‖coef p u j * mode p j x‖ := norm_tsum_le_tsum_norm hsum_term
    _ ≤ ∑' j : ℕ, Real.sqrt 2 * |coef p u j| := by
        refine Summable.tsum_le_tsum (fun j => ?_) hsum_term ((summable_abs_coef hL u).mul_left _)
        rw [Real.norm_eq_abs, abs_mul]
        calc |coef p u j| * |mode p j x|
            ≤ |coef p u j| * Real.sqrt 2 := mul_le_mul_of_nonneg_left (mode_abs_le p j x) (abs_nonneg _)
          _ = Real.sqrt 2 * |coef p u j| := mul_comm _ _
    _ = Real.sqrt 2 * ∑' j : ℕ, |coef p u j| := tsum_mul_left
    _ ≤ Real.sqrt 2 * (Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖u‖) := by gcongr
    _ = Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖u‖ := by ring

end FoldExit.Spectral
