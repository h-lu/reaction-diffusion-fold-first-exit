module

public import Solution.Spectral.Scale
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Cosine multiplication, spectral Sobolev algebra bounds (3.2), and tail product rule (7.9a)

Defines the spectral multiplication `specMul p u v` directly on physical cosine
coefficients via `mode_mul`, avoiding weak-derivative machinery. Proves:
- `specMul_bound`: `‖u * v‖_j ≤ C_k ‖u‖_k ‖v‖_j` for integer `k ≥ 1`, `0 ≤ j ≤ k`.
- `specMul_neg_one`: `‖u * v‖_{-1} ≤ C ‖u‖_0 ‖v‖_0`.
- `specMul_neg_bound`: `‖u * v‖_j ≤ C_k ‖u‖_k ‖v‖_j` for integer `k ≥ 1`, `-k ≤ j ≤ 0` (by `ℓ²` duality).
- `specMul_tail_half`: `(7.9a)` `‖(1 - P_n)(u * v)‖_h ≤ C (‖(1 - P_{n/2}) u‖_h + ‖(1 - P_{n/2}) v‖_h)`.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped Real ENNReal NNReal
set_option autoImplicit false

namespace FoldExit.Spectral

/-! ### Physical cosine coefficient multiplication (exact convolution of even sequences) -/

/-- Even-sequence extension of physical cosine coefficients to `ℤ`:
`evenCoef c k = if k = 0 then c 0 else c k.natAbs / √2`.
Then `∑' j : ℕ, c j * mode p j x = ∑' k : ℤ, evenCoef c k * cos(k π (x + L/2) / L)`. -/
def evenCoef (c : ℕ → ℝ) (k : ℤ) : ℝ :=
  if k = 0 then c 0 else c k.natAbs / Real.sqrt 2

/-- Cosine coefficient of the product of two cosine series, written purely in terms
of the physical cosine coefficients `a, b : ℕ → ℝ`. -/
def cosProd (a b : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then ∑' n : ℕ, a n * b n
  else (a 0 * b m + b 0 * a m) +
    (Real.sqrt 2)⁻¹ * (
      (∑' k : ℕ, if 0 < k ∧ k < m then a k * b (m - k) else 0) +
      (∑' n : ℕ, if 0 < n then a (n + m) * b n + a n * b (n + m) else 0))

/-- Symmetrized convolution of even sequences `α, β : ℤ → ℝ` at frequency `m : ℕ`. -/
def evenConv (α β : ℤ → ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℤ, α k * β ((m : ℤ) - k)

/-- Relation between `cosProd` and `evenConv` via `evenCoef`:
`cosProd a b 0 = evenConv (evenCoef a) (evenCoef b) 0`, and for `m ≥ 1`,
`cosProd a b m = √2 * evenConv (evenCoef a) (evenCoef b) m`. -/
def cosConv (a b : ℕ → ℝ) (m : ℕ) : ℝ :=
  (if m = 0 then 1 else Real.sqrt 2) * evenConv (evenCoef a) (evenCoef b) m

theorem evenCoef_neg (c : ℕ → ℝ) (k : ℤ) : evenCoef c (-k) = evenCoef c k := by
  unfold evenCoef; simp [Int.natAbs_neg]

theorem evenCoef_zero (c : ℕ → ℝ) : evenCoef c 0 = c 0 := by simp [evenCoef]

theorem evenCoef_abs_le (c : ℕ → ℝ) (k : ℤ) : |evenCoef c k| ≤ |c k.natAbs| := by
  unfold evenCoef
  split_ifs with hk
  · subst hk; simp
  · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact div_le_self (abs_nonneg _) (Real.le_sqrt_of_sq_le (by norm_num))

/-- `ℓ²(ℤ)` norm squared of `evenCoef c` equals `ℓ²(ℕ)` norm squared of `c`. -/
theorem summable_evenCoef_sq {c : ℕ → ℝ} (hc : Summable fun j : ℕ => (c j) ^ 2) :
    Summable fun k : ℤ => (evenCoef c k) ^ 2 := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hc
    have h := sq_le_sq.mpr (by simpa [evenCoef_abs_le] using evenCoef_abs_le c (n : ℤ))
    simpa [Int.natAbs_natCast] using h
  · refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hc
    have h := sq_le_sq.mpr (by simpa [evenCoef_abs_le] using evenCoef_abs_le c (-(n : ℤ)))
    simpa [Int.natAbs_neg, Int.natAbs_natCast] using h

theorem tsum_evenCoef_sq {c : ℕ → ℝ} (hc : Summable fun j : ℕ => (c j) ^ 2) :
    ∑' k : ℤ, (evenCoef c k) ^ 2 = ∑' j : ℕ, (c j) ^ 2 := by
  have he := summable_evenCoef_sq hc
  rw [tsum_int_eq_zero_add_tsum_pnat he, evenCoef_zero]
  have hpair : ∑' n : ℕ+, ((evenCoef c (n : ℤ)) ^ 2 + (evenCoef c (-(n : ℤ))) ^ 2) =
      ∑' n : ℕ, (c (n + 1)) ^ 2 := by
    rw [← Equiv.pnatEquivNat.tsum_eq]
    refine tsum_congr fun n => ?_
    have hp : (n : ℤ) ≠ 0 := by positivity
    have hn : (-(n : ℤ)) ≠ 0 := neg_ne_zero.mpr hp
    have hnat : ((n : ℤ)).natAbs = (n : ℕ) := Int.natAbs_natCast n
    have hneg : (-(n : ℤ)).natAbs = (n : ℕ) := by rw [Int.natAbs_neg, Int.natAbs_natCast]
    have hval : (Equiv.pnatEquivNat n : ℕ) + 1 = (n : ℕ) := Nat.succ_pred_eq_of_pos n.pos
    simp only [evenCoef, hp, hn, ↓reduceIte, hnat, hneg, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hval]
    ring
  rw [hc.tsum_eq_zero_add, ← hpair]
  have hs1 : Summable fun n : ℕ+ => (evenCoef c (n : ℤ)) ^ 2 :=
    he.comp_injective fun _ _ h => PNat.coe_injective (Int.ofNat.inj h)
  have hs2 : Summable fun n : ℕ+ => (evenCoef c (-(n : ℤ))) ^ 2 :=
    he.comp_injective fun _ _ h => PNat.coe_injective (Int.ofNat.inj (neg_injective h))
  rw [add_assoc, ← hs1.tsum_add hs2]

/-- `ℓ¹(ℤ)` norm of `evenCoef c` bounded by `2 * ∑' j, |c j|`. -/
theorem summable_abs_evenCoef {c : ℕ → ℝ} (hc : Summable fun j : ℕ => |c j|) :
    Summable fun k : ℤ => |evenCoef c k| := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun n => by simpa using evenCoef_abs_le c n) hc
  · exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun n => by simpa [Int.natAbs_neg] using evenCoef_abs_le c (-(n : ℤ))) hc

theorem tsum_abs_evenCoef_le {c : ℕ → ℝ} (hc : Summable fun j : ℕ => |c j|) :
    ∑' k : ℤ, |evenCoef c k| ≤ 2 * ∑' j : ℕ, |c j| := by
  have he := summable_abs_evenCoef hc
  rw [tsum_int_eq_zero_add_tsum_pnat he, evenCoef_zero]
  have hsum_pnat : Summable fun n : ℕ+ => |evenCoef c (n : ℤ)| + |evenCoef c (-(n : ℤ))| :=
    (he.comp_injective fun _ _ h => PNat.coe_injective (Int.ofNat.inj h)).add
      (he.comp_injective fun _ _ h => PNat.coe_injective (Int.ofNat.inj (neg_injective h)))
  have hsum_rhs : Summable fun n : ℕ+ => 2 * |c (n : ℕ)| := by
    have h1 : Summable fun n : ℕ => 2 * |c (n + 1)| := ((summable_nat_add_iff 1).mpr hc).mul_left 2
    rw [← Equiv.pnatEquivNat.summable_iff] at h1
    refine h1.congr fun n => ?_
    simp
  have hle_pnat : ∑' n : ℕ+, (|evenCoef c (n : ℤ)| + |evenCoef c (-(n : ℤ))|) ≤
      ∑' n : ℕ+, 2 * |c (n : ℕ)| :=
    Summable.tsum_le_tsum (fun n => by
      have h1 := evenCoef_abs_le c (n : ℤ)
      have h2 := evenCoef_abs_le c (-(n : ℤ))
      simp only [Int.natAbs_natCast, Int.natAbs_neg] at h1 h2
      linarith) hsum_pnat hsum_rhs
  have hrhs_eq : ∑' n : ℕ+, 2 * |c (n : ℕ)| = 2 * ∑' n : ℕ, |c (n + 1)| := by
    rw [← tsum_mul_left, ← Equiv.pnatEquivNat.tsum_eq]
    refine tsum_congr fun n => ?_
    simp
  have hs1 : Summable fun n : ℕ+ => |evenCoef c (n : ℤ)| :=
    he.comp_injective fun _ _ h => PNat.coe_injective (Int.ofNat.inj h)
  have hs2 : Summable fun n : ℕ+ => |evenCoef c (-(n : ℤ))| :=
    he.comp_injective fun _ _ h => PNat.coe_injective (Int.ofNat.inj (neg_injective h))
  rw [hrhs_eq] at hle_pnat
  rw [hc.tsum_eq_zero_add]
  have hadd := hs1.tsum_add hs2
  linarith [hle_pnat, hadd, abs_nonneg (c 0)]

/-! ### Weighted `ℓ¹ * ℓ² → ℓ²` Young convolution inequality on `ℤ` -/

/-- Classical Young's inequality on `ℤ`: `∑_m (∑_k |f k| |g (m - k)|)^2 ≤ (∑_k |f k|)^2 * (∑_k |g k|^2)`. -/
theorem young_l1_l2_int {f g : ℤ → ℝ}
    (hf : Summable fun k : ℤ => |f k|)
    (hg : Summable fun k : ℤ => (g k) ^ 2) :
    Summable (fun m : ℤ => (∑' k : ℤ, |f k| * |g (m - k)|) ^ 2) ∧
    (∑' m : ℤ, (∑' k : ℤ, |f k| * |g (m - k)|) ^ 2) ≤
      (∑' k : ℤ, |f k|) ^ 2 * ∑' k : ℤ, (g k) ^ 2 := by
  set F := ∑' k : ℤ, |f k|
  have hF : 0 ≤ F := tsum_nonneg fun _ => abs_nonneg _
  have hpt : ∀ m : ℤ,
      Summable (fun k : ℤ => |f k| * |g (m - k)|) ∧
      (∑' k : ℤ, |f k| * |g (m - k)|) ^ 2 ≤ F * ∑' k : ℤ, |f k| * (g (m - k)) ^ 2 := by
    intro m
    have hg_shift : Summable fun k : ℤ => (g (m - k)) ^ 2 :=
      hg.comp_injective (fun a b hab => by omega)
    have hfg_sum : Summable fun k : ℤ => |f k| * (g (m - k)) ^ 2 := by
      -- Since f ∈ ℓ¹ ⊆ ℓ∞, |f k| ≤ F
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (sq_nonneg _))
        (fun k => mul_le_mul_of_nonneg_right (hf.le_tsum k fun _ _ => abs_nonneg _) (sq_nonneg _))
        (hg_shift.mul_left F)
    have hconv_sum : Summable fun k : ℤ => |f k| * |g (m - k)| := by
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (fun k => ?_) ((hf.add hfg_sum).mul_left (1 / 2))
      have : 2 * |f k| * |g (m - k)| ≤ |f k| + |f k| * (g (m - k)) ^ 2 := by
        nlinarith [sq_nonneg (1 - |g (m - k)|), abs_nonneg (f k), sq_abs (g (m - k))]
      linarith
    refine ⟨hconv_sum, ?_⟩
    set S := ∑' k : ℤ, |f k| * (g (m - k)) ^ 2
    have hS : 0 ≤ S := tsum_nonneg fun k => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    by_cases hF0 : F = 0
    · have hf0 : ∀ k, |f k| = 0 := fun k =>
        le_antisymm (hF0 ▸ hf.le_tsum k fun _ _ => abs_nonneg _) (abs_nonneg _)
      simp [hf0, hF0]
    by_cases hS0 : S = 0
    · have hfg0 : ∀ k, |f k| * (g (m - k)) ^ 2 = 0 := fun k =>
        le_antisymm (hS0 ▸ hfg_sum.le_tsum k fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
          (mul_nonneg (abs_nonneg _) (sq_nonneg _))
      have hzero : ∀ k, |f k| * |g (m - k)| = 0 := fun k => by
        rcases mul_eq_zero.mp (hfg0 k) with h | h
        · simp [h]
        · simp [sq_eq_zero_iff.mp h]
      simp [hzero, hS0]
    have hFp : 0 < F := lt_of_le_of_ne hF (Ne.symm hF0)
    have hSp : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
    have hcs : (∑' k : ℤ, |f k| * |g (m - k)|) / (Real.sqrt F * Real.sqrt S) ≤ 1 := by
      rw [← tsum_div_const]
      calc ∑' k : ℤ, (|f k| * |g (m - k)|) / (Real.sqrt F * Real.sqrt S)
          ≤ ∑' k : ℤ, (1 / 2 : ℝ) * (|f k| / F + |f k| * (g (m - k)) ^ 2 / S) := by
            refine Summable.tsum_le_tsum (fun k => ?_) (hconv_sum.div_const _)
              (((hf.div_const F).add (hfg_sum.div_const S)).mul_left (1 / 2))
            set a := Real.sqrt (|f k| / F)
            set b := Real.sqrt (|f k| * (g (m - k)) ^ 2 / S)
            have ha_sq : a ^ 2 = |f k| / F := Real.sq_sqrt (div_nonneg (abs_nonneg _) hFp.le)
            have hb_sq : b ^ 2 = |f k| * (g (m - k)) ^ 2 / S :=
              Real.sq_sqrt (div_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) hSp.le)
            have hab : a * b = (|f k| * |g (m - k)|) / (Real.sqrt F * Real.sqrt S) := by
              rw [← Real.sqrt_mul (div_nonneg (abs_nonneg _) hFp.le)]
              have : (|f k| / F) * (|f k| * (g (m - k)) ^ 2 / S) =
                  ((|f k| * |g (m - k)|) / (Real.sqrt F * Real.sqrt S)) ^ 2 := by
                have hfk : |f k| ^ 2 = (f k) ^ 2 := sq_abs (f k)
                have hgk : |g (m - k)| ^ 2 = (g (m - k)) ^ 2 := sq_abs (g (m - k))
                rw [div_pow, mul_pow, mul_pow, hfk, hgk, Real.sq_sqrt hFp.le, Real.sq_sqrt hSp.le]
                have hsqf : |f k| * |f k| = (f k) ^ 2 := by rw [← sq, hfk]
                field_simp [hFp.ne', hSp.ne']
                linear_combination (g (m - k)) ^ 2 * hsqf
              rw [this, Real.sqrt_sq (div_nonneg (mul_nonneg (abs_nonneg (f k)) (abs_nonneg (g (m - k)))) (by positivity))]
            nlinarith [sq_nonneg (a - b), ha_sq, hb_sq, hab]
        _ = (1 / 2 : ℝ) * (F / F + S / S) := by
            rw [tsum_mul_left, Summable.tsum_add (hf.div_const F) (hfg_sum.div_const S),
              tsum_div_const, tsum_div_const]
        _ = 1 := by field_simp [hF0, hS0]; ring
    rw [div_le_one (by positivity)] at hcs
    have hsq : (∑' k : ℤ, |f k| * |g (m - k)|) ^ 2 ≤ (Real.sqrt F * Real.sqrt S) ^ 2 :=
      pow_le_pow_left₀ (tsum_nonneg fun k => mul_nonneg (abs_nonneg (f k)) (abs_nonneg (g (m - k)))) hcs 2
    rw [mul_pow, Real.sq_sqrt hFp.le, Real.sq_sqrt hSp.le] at hsq
    exact hsq
  -- Tonelli on ℤ × ℤ for ∑_m ∑_k |f k| * g(m - k)^2
  have hprod_sum : Summable fun p : ℤ × ℤ => |f p.1| * (g (p.2 - p.1)) ^ 2 := by
    have hrow : ∀ k : ℤ, Summable fun m : ℤ => |f k| * (g (m - k)) ^ 2 := fun k =>
      (hg.comp_injective (fun a b hab => by omega)).mul_left |f k|
    have hrow_sum : ∀ k : ℤ, ∑' m : ℤ, |f k| * (g (m - k)) ^ 2 = |f k| * ∑' j : ℤ, (g j) ^ 2 := by
      intro k
      rw [tsum_mul_left]; congr 1
      exact (Equiv.subRight k).tsum_eq (fun j => (g j) ^ 2)
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg (f p.1)) (sq_nonneg _))).mpr
      ⟨hrow, ?_⟩
    simp_rw [hrow_sum]
    exact hf.mul_right _
  have hcol_sum : Summable fun m : ℤ => ∑' k : ℤ, |f k| * (g (m - k)) ^ 2 :=
    (summable_prod_of_nonneg (fun p : ℤ × ℤ => mul_nonneg (abs_nonneg (f p.2)) (sq_nonneg _))).mp
      (hprod_sum.comp_injective (Equiv.prodComm ℤ ℤ).injective) |>.2
  have htsum_eq : ∑' m : ℤ, ∑' k : ℤ, |f k| * (g (m - k)) ^ 2 = F * ∑' j : ℤ, (g j) ^ 2 := by
    have hcomm := (hprod_sum.comp_injective (Equiv.prodComm ℤ ℤ).injective).tsum_comm'
      (f := fun m k => |f k| * (g (m - k)) ^ 2)
      (fun m => by
        have hg_s : Summable fun k : ℤ => (g (m - k)) ^ 2 := hg.comp_injective (fun a b hab => by omega)
        exact Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (sq_nonneg _))
          (fun k => mul_le_mul_of_nonneg_right (hf.le_tsum k fun _ _ => abs_nonneg _) (sq_nonneg _))
          (hg_s.mul_left F))
      (fun k => (hg.comp_injective (fun a b hab => by omega)).mul_left |f k|)
    rw [← hcomm]
    have hrow_sum : ∀ k : ℤ, ∑' m : ℤ, |f k| * (g (m - k)) ^ 2 = |f k| * ∑' j : ℤ, (g j) ^ 2 := by
      intro k; rw [tsum_mul_left]; congr 1
      exact (Equiv.subRight k).tsum_eq (fun j => (g j) ^ 2)
    simp_rw [hrow_sum, tsum_mul_right]; rfl
  have hres_sum : Summable fun m : ℤ => (∑' k : ℤ, |f k| * |g (m - k)|) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => (hpt m).2) (hcol_sum.mul_left F)
  refine ⟨hres_sum, ?_⟩
  calc ∑' m : ℤ, (∑' k : ℤ, |f k| * |g (m - k)|) ^ 2
      ≤ ∑' m : ℤ, F * ∑' k : ℤ, |f k| * (g (m - k)) ^ 2 :=
        Summable.tsum_le_tsum (fun m => (hpt m).2) hres_sum (hcol_sum.mul_left F)
    _ = F * ∑' m : ℤ, ∑' k : ℤ, |f k| * (g (m - k)) ^ 2 := tsum_mul_left
    _ = F ^ 2 * ∑' j : ℤ, (g j) ^ 2 := by rw [htsum_eq]; ring

/-! ### Spectral product operator `specMul` and Sobolev algebra estimates (3.2) -/

/-- Spectral weight `q_p(|k|)` extended evenly to `k : ℤ`. -/
def qInt (p : Model) (k : ℤ) : ℝ := q p k.natAbs

theorem qInt_ge_one (p : Model) (k : ℤ) : 1 ≤ qInt p k := q_ge_one p k.natAbs

theorem qInt_pos (p : Model) (k : ℤ) : 0 < qInt p k := q_pos p k.natAbs

theorem qInt_rpow_pos (p : Model) (k : ℤ) (s : ℝ) : 0 < qInt p k ^ s :=
  Real.rpow_pos_of_pos (qInt_pos p k) s

/-- Peetre inequality on `ℤ`: for `s ≥ 0`, `q_m^s ≤ 4^s * (q_k^s + q_{m-k}^s)`. -/
theorem qInt_rpow_le (p : Model) (s : ℝ) (hs : 0 ≤ s) (m k : ℤ) :
    qInt p m ^ s ≤ (4 : ℝ) ^ s * (qInt p k ^ s + qInt p (m - k) ^ s) := by
  have hnat : m.natAbs ≤ k.natAbs + (m - k).natAbs := by omega
  exact q_rpow_add_le p s hs hnat

/-- Spectral product of two `X`-elements (in `X` coordinates, `√q_j * coef`). -/
def specMul (p : Model) (u v : X) : X :=
  bundle fun m => Real.sqrt (q p m) * cosConv (coef p u) (coef p v) m

/-- `L^2`-norm product bound: `‖specMul u v‖_0 ≤ C_L ‖u‖_1 ‖v‖_0`. -/
theorem specMul_zero_le {p : Model} (hL : 0 < p.L) (u v : X) :
    let cu := coef p u
    let cv := coef p v
    let cprod := cosConv cu cv
    Summable (fun m : ℕ => (cprod m) ^ 2) ∧
    Real.sqrt (∑' m : ℕ, (cprod m) ^ 2) ≤
      2 * Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖u‖ * spatial p 0 v := by
  intro cu cv cprod
  have hcu_l1 : Summable fun j : ℕ => |cu j| := summable_abs_coef hL u
  have hcv_l2 : Summable fun j : ℕ => (cv j) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_) (summable_sq v)
    simp only [cv, coef, div_pow, Real.sq_sqrt (q_pos p j).le]
    exact div_le_self (sq_nonneg _) (q_ge_one p j)
  have hf := summable_abs_evenCoef hcu_l1
  have hg := summable_evenCoef_sq hcv_l2
  obtain ⟨hsum_z, hbd_z⟩ := young_l1_l2_int hf hg
  have hpt : ∀ m : ℕ, (cprod m) ^ 2 ≤ 2 * (∑' k : ℤ, |evenCoef cu k| * |evenCoef cv ((m : ℤ) - k)|) ^ 2 := by
    intro m
    have hfac : (if m = 0 then (1 : ℝ) else Real.sqrt 2) ^ 2 ≤ 2 := by
      split_ifs <;> norm_num
    have hconv_sum : Summable fun k : ℤ => |evenCoef cu k| * |evenCoef cv ((m : ℤ) - k)| := by
      have hg_s : Summable fun k : ℤ => (evenCoef cv ((m : ℤ) - k)) ^ 2 :=
        hg.comp_injective (fun a b hab => by omega)
      have hfg : Summable fun k : ℤ => |evenCoef cu k| * (evenCoef cv ((m : ℤ) - k)) ^ 2 :=
        Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (sq_nonneg _))
          (fun k => mul_le_mul_of_nonneg_right (hf.le_tsum k fun _ _ => abs_nonneg _) (sq_nonneg _))
          (hg_s.mul_left _)
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (fun k => ?_) ((hf.add hfg).mul_left (1 / 2))
      have : 2 * |evenCoef cu k| * |evenCoef cv ((m : ℤ) - k)| ≤
          |evenCoef cu k| + |evenCoef cu k| * (evenCoef cv ((m : ℤ) - k)) ^ 2 := by
        nlinarith [sq_nonneg (1 - |evenCoef cv ((m : ℤ) - k)|), abs_nonneg (evenCoef cu k),
          sq_abs (evenCoef cv ((m : ℤ) - k))]
      linarith
    have habs : |evenConv (evenCoef cu) (evenCoef cv) m| ≤
        ∑' k : ℤ, |evenCoef cu k| * |evenCoef cv ((m : ℤ) - k)| := by
      have hnorm : Summable fun k : ℤ => ‖evenCoef cu k * evenCoef cv ((m : ℤ) - k)‖ :=
        hconv_sum.congr fun k => by rw [Real.norm_eq_abs, abs_mul]
      calc |∑' k : ℤ, evenCoef cu k * evenCoef cv ((m : ℤ) - k)|
          ≤ ∑' k : ℤ, ‖evenCoef cu k * evenCoef cv ((m : ℤ) - k)‖ :=
            norm_tsum_le_tsum_norm hnorm
        _ = ∑' k : ℤ, |evenCoef cu k| * |evenCoef cv ((m : ℤ) - k)| := by
            refine tsum_congr fun k => by rw [Real.norm_eq_abs, abs_mul]
    simp only [cprod, cosConv, mul_pow]
    calc (if m = 0 then (1 : ℝ) else Real.sqrt 2) ^ 2 * (evenConv (evenCoef cu) (evenCoef cv) m) ^ 2
        ≤ 2 * (evenConv (evenCoef cu) (evenCoef cv) m) ^ 2 :=
          mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
      _ ≤ 2 * (∑' k : ℤ, |evenCoef cu k| * |evenCoef cv ((m : ℤ) - k)|) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact sq_le_sq.mpr (by
            rwa [abs_of_nonneg (tsum_nonneg fun k =>
              mul_nonneg (abs_nonneg (evenCoef cu k)) (abs_nonneg (evenCoef cv ((m : ℤ) - k))))])
  have hsum_nat : Summable fun m : ℕ => (cprod m) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt
      ((hsum_z.comp_injective Nat.cast_injective).mul_left 2)
  refine ⟨hsum_nat, ?_⟩
  have hcs_cu : ∑' j : ℕ, |cu j| ≤ Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖u‖ := by
    have hq_sum := summable_inv_q hL
    have hu_sum := summable_sq u
    set A := ∑' j : ℕ, (q p j)⁻¹
    set B := ∑' j : ℕ, (u j) ^ 2
    have hA : 0 < A := lt_of_lt_of_le (inv_pos.mpr (q_pos p 0))
      (hq_sum.le_tsum 0 fun k _ => inv_nonneg.mpr (q_pos p k).le)
    by_cases hB0 : B = 0
    · have hu0 : ∀ j, u j = 0 := fun j =>
        sq_eq_zero_iff.mp (le_antisymm (hB0 ▸ hu_sum.le_tsum j fun _ _ => sq_nonneg _) (sq_nonneg _))
      have : ∑' j : ℕ, |cu j| = 0 := by simp [cu, coef, hu0]
      rw [this]; positivity
    have hBp : 0 < B := lt_of_le_of_ne (tsum_nonneg fun _ => sq_nonneg _) (Ne.symm hB0)
    have hdiv : (∑' j : ℕ, |cu j|) / (Real.sqrt A * Real.sqrt B) ≤ 1 := by
      rw [← tsum_div_const]
      calc ∑' j : ℕ, |cu j| / (Real.sqrt A * Real.sqrt B)
          ≤ ∑' j : ℕ, (1 / 2 : ℝ) * ((q p j)⁻¹ / A + (u j) ^ 2 / B) := by
            refine Summable.tsum_le_tsum (fun j => ?_) (hcu_l1.div_const _)
              (((hq_sum.div_const A).add (hu_sum.div_const B)).mul_left (1 / 2))
            simp only [cu, coef, abs_div, abs_of_pos (Real.sqrt_pos_of_pos (q_pos p j))]
            set a := (Real.sqrt (q p j) * Real.sqrt A)⁻¹
            set b := |u j| / Real.sqrt B
            have ha_sq : a ^ 2 = (q p j)⁻¹ / A := by
              simp only [a, inv_pow, mul_pow, Real.sq_sqrt (q_pos p j).le, Real.sq_sqrt hA.le]; ring
            have hb_sq : b ^ 2 = (u j) ^ 2 / B := by
              simp only [b, div_pow, sq_abs, Real.sq_sqrt hBp.le]
            have hab : a * b = |u j| / Real.sqrt (q p j) / (Real.sqrt A * Real.sqrt B) := by
              simp only [a, b, div_eq_mul_inv, mul_inv]; ring
            nlinarith [sq_nonneg (a - b), ha_sq, hb_sq, hab]
        _ = (1 / 2 : ℝ) * (A / A + B / B) := by
            rw [tsum_mul_left, Summable.tsum_add (hq_sum.div_const A) (hu_sum.div_const B),
              tsum_div_const, tsum_div_const]
        _ = 1 := by field_simp [hA.ne', hB0]; ring
    rw [div_le_one (by positivity)] at hdiv
    have hBn : Real.sqrt B = ‖u‖ := by
      change Real.sqrt (∑' j : ℕ, (u j) ^ 2) = ‖u‖
      rw [← norm_sq_eq_tsum, Real.sqrt_sq (norm_nonneg u)]
    simpa [hBn] using hdiv
  have htsum_nat : ∑' m : ℕ, (cprod m) ^ 2 ≤
      2 * (∑' k : ℤ, |evenCoef cu k|) ^ 2 * ∑' k : ℤ, (evenCoef cv k) ^ 2 := by
    calc ∑' m : ℕ, (cprod m) ^ 2
        ≤ ∑' m : ℕ, 2 * (∑' k : ℤ, |evenCoef cu k| * |evenCoef cv ((m : ℤ) - k)|) ^ 2 :=
          Summable.tsum_le_tsum hpt hsum_nat ((hsum_z.comp_injective Nat.cast_injective).mul_left 2)
      _ = 2 * ∑' m : ℕ, (∑' k : ℤ, |evenCoef cu k| * |evenCoef cv ((m : ℤ) - k)|) ^ 2 :=
          tsum_mul_left
      _ ≤ 2 * ∑' m : ℤ, (∑' k : ℤ, |evenCoef cu k| * |evenCoef cv (m - k)|) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact (hsum_z.comp_injective Nat.cast_injective).tsum_le_tsum_of_inj
            (fun m : ℕ => (m : ℤ)) Nat.cast_injective
            (fun _ _ => sq_nonneg _) (fun _ => le_rfl) hsum_z
      _ ≤ 2 * ((∑' k : ℤ, |evenCoef cu k|) ^ 2 * ∑' k : ℤ, (evenCoef cv k) ^ 2) :=
          mul_le_mul_of_nonneg_left hbd_z (by norm_num)
      _ = _ := by ring
  have hcv_eq : ∑' k : ℤ, (evenCoef cv k) ^ 2 = spatial p 0 v ^ 2 := by
    rw [tsum_evenCoef_sq hcv_l2, spatial, ite_eq_left rfl,
      Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  have hcu_eq : ∑' k : ℤ, |evenCoef cu k| ≤ 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖u‖ :=
    (tsum_abs_evenCoef_le hcu_l1).trans (by linarith [hcs_cu])
  rw [hcv_eq] at htsum_nat
  have hsq : ∑' m : ℕ, (cprod m) ^ 2 ≤
      (2 * Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖u‖ * spatial p 0 v) ^ 2 := by
    refine htsum_nat.trans ?_
    have hsp_nn : 0 ≤ spatial p 0 v := Real.sqrt_nonneg _
    have hcu_sq : (∑' k : ℤ, |evenCoef cu k|) ^ 2 ≤
        (2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖u‖) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _), abs_of_nonneg (by positivity)]
        exact hcu_eq)
    calc 2 * (∑' k : ℤ, |evenCoef cu k|) ^ 2 * spatial p 0 v ^ 2
        ≤ 2 * (2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖u‖) ^ 2 * spatial p 0 v ^ 2 := by
          gcongr
      _ = (2 * Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖u‖ * spatial p 0 v) ^ 2 := by
          simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  calc Real.sqrt (∑' m : ℕ, (cprod m) ^ 2)
      ≤ Real.sqrt ((2 * Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖u‖ * spatial p 0 v) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = 2 * Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖u‖ * spatial p 0 v :=
        Real.sqrt_sq (by unfold spatial; positivity)

/-! ### Weighted Sobolev algebra, duality, and tail product bounds (3.2), (7.9a) -/

/-- Weighted `ℓ¹(ℤ)` embedding: `∑' k : ℤ, |evenCoef c k| ≤ 2 * √(∑' j, q_j⁻¹) * √(∑' j, q_j * c_j²)`. -/
theorem tsum_abs_evenCoef_le_H1 {p : Model} (hL : 0 < p.L) {c : ℕ → ℝ}
    (hc : Summable fun j : ℕ => q p j * (c j) ^ 2) :
    Summable (fun j : ℕ => |c j|) ∧
    ∑' k : ℤ, |evenCoef c k| ≤
      2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * Real.sqrt (∑' j : ℕ, q p j * (c j) ^ 2) := by
  have hq_sum := summable_inv_q hL
  have hcs_pt : ∀ j : ℕ, |c j| ≤ (1 / 2 : ℝ) * ((q p j)⁻¹ + q p j * (c j) ^ 2) := by
    intro j
    have hq := q_pos p j
    have hsq := sq_nonneg ((Real.sqrt (q p j))⁻¹ - Real.sqrt (q p j) * |c j|)
    have h1 : ((Real.sqrt (q p j))⁻¹) ^ 2 = (q p j)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hq.le]
    have h2 : (Real.sqrt (q p j) * |c j|) ^ 2 = q p j * (c j) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq.le, sq_abs]
    have h3 : (Real.sqrt (q p j))⁻¹ * (Real.sqrt (q p j) * |c j|) = |c j| := by
      field_simp [(Real.sqrt_pos_of_pos hq).ne']
    nlinarith [hsq, h1, h2, h3]
  have hcl1 : Summable fun j : ℕ => |c j| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hcs_pt
      ((hq_sum.add hc).mul_left (1 / 2))
  refine ⟨hcl1, ?_⟩
  set A := ∑' j : ℕ, (q p j)⁻¹
  set B := ∑' j : ℕ, q p j * (c j) ^ 2
  have hA : 0 < A := lt_of_lt_of_le (inv_pos.mpr (q_pos p 0))
    (hq_sum.le_tsum 0 fun k _ => inv_nonneg.mpr (q_pos p k).le)
  have hnat : ∑' j : ℕ, |c j| ≤ Real.sqrt A * Real.sqrt B := by
    by_cases hB0 : B = 0
    · have hc0 : ∀ j, c j = 0 := fun j => by
        have hle : q p j * (c j) ^ 2 ≤ 0 := by
          calc q p j * (c j) ^ 2 ≤ ∑' k, q p k * (c k) ^ 2 :=
                hc.le_tsum j (fun k _ => mul_nonneg (q_pos p k).le (sq_nonneg _))
            _ = 0 := hB0
        have h0 : q p j * (c j) ^ 2 = 0 := le_antisymm hle (mul_nonneg (q_pos p j).le (sq_nonneg _))
        rcases mul_eq_zero.mp h0 with h | h
        · linarith [q_pos p j]
        · exact sq_eq_zero_iff.mp h
      simp [hc0]; positivity
    have hBp : 0 < B := lt_of_le_of_ne (tsum_nonneg fun k => mul_nonneg (q_pos p k).le (sq_nonneg _))
      (Ne.symm hB0)
    have hdiv : (∑' j : ℕ, |c j|) / (Real.sqrt A * Real.sqrt B) ≤ 1 := by
      rw [← tsum_div_const]
      calc ∑' j : ℕ, |c j| / (Real.sqrt A * Real.sqrt B)
          ≤ ∑' j : ℕ, (1 / 2 : ℝ) * ((q p j)⁻¹ / A + q p j * (c j) ^ 2 / B) := by
            refine Summable.tsum_le_tsum (fun j => ?_) (hcl1.div_const _)
              (((hq_sum.div_const A).add (hc.div_const B)).mul_left (1 / 2))
            have hq := q_pos p j
            set a := (Real.sqrt (q p j) * Real.sqrt A)⁻¹
            set b := Real.sqrt (q p j) * |c j| / Real.sqrt B
            have ha_sq : a ^ 2 = (q p j)⁻¹ / A := by
              simp only [a, inv_pow, mul_pow, Real.sq_sqrt hq.le, Real.sq_sqrt hA.le]; ring
            have hb_sq : b ^ 2 = q p j * (c j) ^ 2 / B := by
              simp only [b, div_pow, mul_pow, Real.sq_sqrt hq.le, sq_abs, Real.sq_sqrt hBp.le]
            have hab : a * b = |c j| / (Real.sqrt A * Real.sqrt B) := by
              simp only [a, b]
              field_simp [(Real.sqrt_pos_of_pos hq).ne', (Real.sqrt_pos_of_pos hA).ne',
                (Real.sqrt_pos_of_pos hBp).ne']
            nlinarith [sq_nonneg (a - b), ha_sq, hb_sq, hab]
        _ = (1 / 2 : ℝ) * (A / A + B / B) := by
            rw [tsum_mul_left, Summable.tsum_add (hq_sum.div_const A) (hc.div_const B),
              tsum_div_const, tsum_div_const]
        _ = 1 := by field_simp [hA.ne', hB0]; ring
    rw [div_le_one (by positivity)] at hdiv
    exact hdiv
  exact (tsum_abs_evenCoef_le hcl1).trans (by linarith [hnat])

/-- Weighted `ℓ²(ℤ)` norm squared of `evenCoef c` equals the weighted `ℓ²(ℕ)` norm squared of `c`. -/
theorem tsum_qInt_evenCoef_sq (p : Model) (s : ℝ) {c : ℕ → ℝ}
    (hc : Summable fun j : ℕ => q p j ^ s * (c j) ^ 2) :
    Summable (fun k : ℤ => qInt p k ^ s * (evenCoef c k) ^ 2) ∧
    ∑' k : ℤ, qInt p k ^ s * (evenCoef c k) ^ 2 = ∑' j : ℕ, q p j ^ s * (c j) ^ 2 := by
  have hrew : ∀ k : ℤ, qInt p k ^ s * (evenCoef c k) ^ 2 =
      (evenCoef (fun j => q p j ^ (s / 2) * c j) k) ^ 2 := by
    intro k
    have hq : 0 < q p k.natAbs := q_pos p k.natAbs
    have hpow : (q p k.natAbs ^ (s / 2)) ^ 2 = qInt p k ^ s := by
      unfold qInt; rw [← Real.rpow_mul_natCast hq.le]; congr 1; ring
    unfold evenCoef
    split_ifs with hk
    · subst hk
      change q p 0 ^ s * c 0 ^ 2 = (q p 0 ^ (s / 2) * c 0) ^ 2
      rw [mul_pow, ← Real.rpow_mul_natCast (q_pos p 0).le]; congr 2; ring
    · change qInt p k ^ s * (c k.natAbs / Real.sqrt 2) ^ 2 =
        (q p k.natAbs ^ (s / 2) * c k.natAbs / Real.sqrt 2) ^ 2
      rw [div_pow, div_pow, mul_pow, hpow]; ring
  have hc' : Summable fun j : ℕ => (q p j ^ (s / 2) * c j) ^ 2 := by
    refine hc.congr fun j => ?_
    rw [mul_pow, ← Real.rpow_mul_natCast (q_pos p j).le]; congr 2; ring
  refine ⟨(summable_evenCoef_sq hc').congr fun k => (hrew k).symm, ?_⟩
  simp_rw [hrew, tsum_evenCoef_sq hc']
  refine tsum_congr fun j => ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (q_pos p j).le]; congr 2; ring

/-- Weighted convolution estimate for physical cosine coefficients:
for `s ≥ 0`, `‖cosConv a b‖_s ≤ C(p, s) * (‖a‖_1 * ‖b‖_s + ‖a‖_s * ‖b‖_1)`.
This gives both the Banach algebra estimate (`s ≥ 1`) and the tame Moser estimate (`s ≥ 0`). -/
theorem cosConv_weighted_bound {p : Model} (hL : 0 < p.L) {s : ℝ} (hs : 0 ≤ s)
    {a b : ℕ → ℝ}
    (ha1 : Summable fun j : ℕ => q p j * (a j) ^ 2)
    (hb1 : Summable fun j : ℕ => q p j * (b j) ^ 2)
    (has : Summable fun j : ℕ => q p j ^ s * (a j) ^ 2)
    (hbs : Summable fun j : ℕ => q p j ^ s * (b j) ^ 2) :
    let CL := 2 * Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)
    let na1 := Real.sqrt (∑' j : ℕ, q p j * (a j) ^ 2)
    let nb1 := Real.sqrt (∑' j : ℕ, q p j * (b j) ^ 2)
    let nas := Real.sqrt (∑' j : ℕ, q p j ^ s * (a j) ^ 2)
    let nbs := Real.sqrt (∑' j : ℕ, q p j ^ s * (b j) ^ 2)
    Summable (fun m : ℕ => q p m ^ s * (cosConv a b m) ^ 2) ∧
    Real.sqrt (∑' m : ℕ, q p m ^ s * (cosConv a b m) ^ 2) ≤
      (2 : ℝ) ^ s * CL * (na1 * nbs + nas * nb1) := by
  intro CL na1 nb1 nas nbs
  set α := evenCoef a
  set β := evenCoef b
  obtain ⟨ha_l1, hα_l1_bd⟩ := tsum_abs_evenCoef_le_H1 hL ha1
  obtain ⟨hb_l1, hβ_l1_bd⟩ := tsum_abs_evenCoef_le_H1 hL hb1
  have hα_l1 : Summable fun k : ℤ => |α k| := summable_abs_evenCoef ha_l1
  have hβ_l1 : Summable fun k : ℤ => |β k| := summable_abs_evenCoef hb_l1
  obtain ⟨hαs_sum, hαs_eq⟩ := tsum_qInt_evenCoef_sq p s has
  obtain ⟨hβs_sum, hβs_eq⟩ := tsum_qInt_evenCoef_sq p s hbs
  let βs : ℤ → ℝ := fun k => qInt p k ^ (s / 2) * β k
  let αs : ℤ → ℝ := fun k => qInt p k ^ (s / 2) * α k
  have hβs_sq : Summable fun k : ℤ => (βs k) ^ 2 := by
    refine hβs_sum.congr fun k => ?_
    simp only [βs, mul_pow, ← Real.rpow_mul_natCast (qInt_pos p k).le]; congr 2; ring
  have hαs_sq : Summable fun k : ℤ => (αs k) ^ 2 := by
    refine hαs_sum.congr fun k => ?_
    simp only [αs, mul_pow, ← Real.rpow_mul_natCast (qInt_pos p k).le]; congr 2; ring
  obtain ⟨hS1_sum, hS1_bd⟩ := young_l1_l2_int hα_l1 hβs_sq
  obtain ⟨hS2_sum, hS2_bd⟩ := young_l1_l2_int hβ_l1 hαs_sq
  let S1 : ℤ → ℝ := fun m => ∑' k : ℤ, |α k| * |βs (m - k)|
  let S2 : ℤ → ℝ := fun m => ∑' k : ℤ, |β k| * |αs (m - k)|
  have hpt_z : ∀ m : ℤ,
      qInt p m ^ (s / 2) * |∑' k : ℤ, α k * β (m - k)| ≤ (2 : ℝ) ^ s * (S1 m + S2 m) := by
    intro m
    have hpeetre : ∀ k : ℤ, qInt p m ^ (s / 2) ≤ (2 : ℝ) ^ s * (qInt p k ^ (s / 2) + qInt p (m - k) ^ (s / 2)) := by
      intro k
      have h := qInt_rpow_le p (s / 2) (by linarith) m k
      have h4 : (4 : ℝ) ^ (s / 2) = (2 : ℝ) ^ s := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
        congr 1; ring
      rwa [h4] at h
    have hα_s_conv : Summable fun k : ℤ => |α k| * |βs (m - k)| := by
      have hgs : Summable fun k : ℤ => (βs (m - k)) ^ 2 := hβs_sq.comp_injective (fun x y h => by omega)
      set Fα := ∑' j : ℤ, |α j|
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (fun k => ?_)
        ((hα_l1.add (hgs.mul_left Fα)).mul_left (1 / 2))
      have hbd := hα_l1.le_tsum k (fun _ _ => abs_nonneg _)
      have ham : |α k| * |βs (m - k)| ≤ (1 / 2 : ℝ) * (|α k| + |α k| * (βs (m - k)) ^ 2) := by
        nlinarith [sq_nonneg (1 - |βs (m - k)|), abs_nonneg (α k), sq_abs (βs (m - k))]
      have hmul : |α k| * (βs (m - k)) ^ 2 ≤ Fα * (βs (m - k)) ^ 2 :=
        mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
      linarith
    have hβ_s_conv : Summable fun k : ℤ => |β k| * |αs (m - k)| := by
      have hgs : Summable fun k : ℤ => (αs (m - k)) ^ 2 := hαs_sq.comp_injective (fun x y h => by omega)
      set Fβ := ∑' j : ℤ, |β j|
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (fun k => ?_)
        ((hβ_l1.add (hgs.mul_left Fβ)).mul_left (1 / 2))
      have hbd := hβ_l1.le_tsum k (fun _ _ => abs_nonneg _)
      have ham : |β k| * |αs (m - k)| ≤ (1 / 2 : ℝ) * (|β k| + |β k| * (αs (m - k)) ^ 2) := by
        nlinarith [sq_nonneg (1 - |αs (m - k)|), abs_nonneg (β k), sq_abs (αs (m - k))]
      have hmul : |β k| * (αs (m - k)) ^ 2 ≤ Fβ * (αs (m - k)) ^ 2 :=
        mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
      linarith
    have hconv_raw : Summable fun k : ℤ => |α k| * |β (m - k)| := by
      refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (fun k => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hα_s_conv
      simp only [βs, abs_mul, abs_of_pos (qInt_rpow_pos p (m - k) (s / 2))]
      exact le_mul_of_one_le_left (abs_nonneg _)
        (Real.one_le_rpow (qInt_ge_one p (m - k)) (by linarith))
    have hshift : ∑' k : ℤ, |αs k| * |β (m - k)| = S2 m := by
      simp only [S2]
      calc ∑' k : ℤ, |αs k| * |β (m - k)|
          = ∑' k : ℤ, |β (m - k)| * |αs k| := tsum_congr fun k => mul_comm _ _
        _ = ∑' k : ℤ, |β k| * |αs (m - k)| := by
            have := (Equiv.subLeft m).tsum_eq (fun k => |β k| * |αs (m - k)|)
            simpa [Equiv.subLeft] using this
    have hterm_le : ∀ k : ℤ,
        qInt p m ^ (s / 2) * (|α k| * |β (m - k)|) ≤
          (2 : ℝ) ^ s * (|αs k| * |β (m - k)| + |α k| * |βs (m - k)|) := by
      intro k
      have hp := hpeetre k
      have hαs_abs : |αs k| = qInt p k ^ (s / 2) * |α k| := by
        simp [αs, abs_mul, abs_of_pos (qInt_rpow_pos p k (s / 2))]
      have hβs_abs : |βs (m - k)| = qInt p (m - k) ^ (s / 2) * |β (m - k)| := by
        simp [βs, abs_mul, abs_of_pos (qInt_rpow_pos p (m - k) (s / 2))]
      rw [hαs_abs, hβs_abs]
      nlinarith [mul_nonneg (abs_nonneg (α k)) (abs_nonneg (β (m - k)))]
    have hαs_b_conv : Summable fun k : ℤ => |αs k| * |β (m - k)| := by
      rw [← (Equiv.subLeft m).summable_iff]
      refine hβ_s_conv.congr fun k => ?_
      simp [Equiv.subLeft, mul_comm]
    calc qInt p m ^ (s / 2) * |∑' k : ℤ, α k * β (m - k)|
        ≤ qInt p m ^ (s / 2) * ∑' k : ℤ, |α k| * |β (m - k)| := by
          apply mul_le_mul_of_nonneg_left _ (qInt_rpow_pos p m (s / 2)).le
          calc |∑' k : ℤ, α k * β (m - k)|
              ≤ ∑' k : ℤ, ‖α k * β (m - k)‖ :=
                norm_tsum_le_tsum_norm (hconv_raw.congr fun k => by rw [Real.norm_eq_abs, abs_mul])
            _ = ∑' k : ℤ, |α k| * |β (m - k)| := tsum_congr fun k => by rw [Real.norm_eq_abs, abs_mul]
      _ = ∑' k : ℤ, qInt p m ^ (s / 2) * (|α k| * |β (m - k)|) := (tsum_mul_left).symm
      _ ≤ ∑' k : ℤ, (2 : ℝ) ^ s * (|αs k| * |β (m - k)| + |α k| * |βs (m - k)|) :=
          Summable.tsum_le_tsum hterm_le (hconv_raw.mul_left _)
            ((hαs_b_conv.add hα_s_conv).mul_left _)
      _ = (2 : ℝ) ^ s * (∑' k : ℤ, |αs k| * |β (m - k)| + ∑' k : ℤ, |α k| * |βs (m - k)|) := by
          rw [tsum_mul_left, hαs_b_conv.tsum_add hα_s_conv]
      _ = (2 : ℝ) ^ s * (S1 m + S2 m) := by rw [hshift]; ring
  have hSsum_z : Summable fun m : ℤ => (S1 m + S2 m) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => by
      nlinarith [sq_nonneg (S1 m - S2 m)]) ((hS1_sum.add hS2_sum).mul_left 2)
  have hpt_nat : ∀ m : ℕ,
      q p m ^ s * (cosConv a b m) ^ 2 ≤ 2 * ((2 : ℝ) ^ s) ^ 2 * (S1 m + S2 m) ^ 2 := by
    intro m
    have hfac : (if m = 0 then (1 : ℝ) else Real.sqrt 2) ^ 2 ≤ 2 := by
      split_ifs <;> norm_num
    have hpow : q p m ^ s = (qInt p m ^ (s / 2)) ^ 2 := by
      unfold qInt; rw [Int.natAbs_natCast, ← Real.rpow_mul_natCast (q_pos p m).le]; congr 1; ring
    have hbd := hpt_z (m : ℤ)
    have hsq : (qInt p (m : ℤ) ^ (s / 2) * |evenConv α β m|) ^ 2 ≤ ((2 : ℝ) ^ s * (S1 m + S2 m)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (qInt_rpow_pos p _ _).le (abs_nonneg _)) hbd 2
    rw [mul_pow, sq_abs] at hsq
    simp only [cosConv, mul_pow, hpow]
    calc (qInt p (m : ℤ) ^ (s / 2)) ^ 2 * ((if m = 0 then 1 else Real.sqrt 2) ^ 2 * evenConv α β m ^ 2)
        = (if m = 0 then 1 else Real.sqrt 2) ^ 2 * ((qInt p (m : ℤ) ^ (s / 2)) ^ 2 * evenConv α β m ^ 2) := by ring
      _ ≤ 2 * ((2 : ℝ) ^ s * (S1 m + S2 m)) ^ 2 := mul_le_mul hfac hsq (by positivity) (by norm_num)
      _ = 2 * ((2 : ℝ) ^ s) ^ 2 * (S1 m + S2 m) ^ 2 := by ring
  have hnat_sum : Summable fun m : ℕ => q p m ^ s * (cosConv a b m) ^ 2 :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (q_rpow_pos p m s).le (sq_nonneg _)) hpt_nat
      ((hSsum_z.comp_injective Nat.cast_injective).mul_left _)
  refine ⟨hnat_sum, ?_⟩
  have hS1_nn : ∀ m, 0 ≤ S1 m := fun m => tsum_nonneg fun k => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hS2_nn : ∀ m, 0 ≤ S2 m := fun m => tsum_nonneg fun k => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have htri : Real.sqrt (∑' m : ℤ, (S1 m + S2 m) ^ 2) ≤
      Real.sqrt (∑' m : ℤ, (S1 m) ^ 2) + Real.sqrt (∑' m : ℤ, (S2 m) ^ 2) := by
    have hprod_s : Summable fun m : ℤ => S1 m * S2 m :=
      Summable.of_nonneg_of_le (fun m => mul_nonneg (hS1_nn m) (hS2_nn m))
        (fun m => by nlinarith [sq_nonneg (S1 m - S2 m)]) ((hS1_sum.add hS2_sum).mul_left (1 / 2))
    set r1 := Real.sqrt (∑' m : ℤ, (S1 m) ^ 2)
    set r2 := Real.sqrt (∑' m : ℤ, (S2 m) ^ 2)
    have hcs : ∑' m : ℤ, S1 m * S2 m ≤ r1 * r2 := by
      by_cases h1 : r1 = 0
      · have hzero : ∀ m, S1 m = 0 := fun m => by
          have : ∑' k : ℤ, (S1 k) ^ 2 = 0 := by
            have := congr_arg (· ^ 2) h1
            rwa [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _), zero_pow (by norm_num)] at this
          exact sq_eq_zero_iff.mp (le_antisymm (this ▸ hS1_sum.le_tsum m fun _ _ => sq_nonneg _) (sq_nonneg _))
        simp [hzero, h1]
      by_cases h2 : r2 = 0
      · have hzero : ∀ m, S2 m = 0 := fun m => by
          have : ∑' k : ℤ, (S2 k) ^ 2 = 0 := by
            have := congr_arg (· ^ 2) h2
            rwa [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _), zero_pow (by norm_num)] at this
          exact sq_eq_zero_iff.mp (le_antisymm (this ▸ hS2_sum.le_tsum m fun _ _ => sq_nonneg _) (sq_nonneg _))
        simp [hzero, h2]
      have hr1p : 0 < r1 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h1)
      have hr2p : 0 < r2 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h2)
      have hdiv : (∑' m : ℤ, S1 m * S2 m) / (r1 * r2) ≤ 1 := by
        rw [← tsum_div_const]
        calc ∑' m : ℤ, S1 m * S2 m / (r1 * r2)
            ≤ ∑' m : ℤ, (1 / 2 : ℝ) * ((S1 m) ^ 2 / r1 ^ 2 + (S2 m) ^ 2 / r2 ^ 2) := by
              refine Summable.tsum_le_tsum (fun m => ?_) (hprod_s.div_const _)
                (((hS1_sum.div_const _).add (hS2_sum.div_const _)).mul_left _)
              have : (S1 m / r1 - S2 m / r2) ^ 2 ≥ 0 := sq_nonneg _
              nlinarith [this, show (S1 m / r1) ^ 2 = S1 m ^ 2 / r1 ^ 2 by ring,
                show (S2 m / r2) ^ 2 = S2 m ^ 2 / r2 ^ 2 by ring,
                show (S1 m / r1) * (S2 m / r2) = S1 m * S2 m / (r1 * r2) by ring]
          _ = (1 / 2 : ℝ) * (r1 ^ 2 / r1 ^ 2 + r2 ^ 2 / r2 ^ 2) := by
              rw [tsum_mul_left, Summable.tsum_add (hS1_sum.div_const _) (hS2_sum.div_const _),
                tsum_div_const, tsum_div_const,
                Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),
                Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
          _ = 1 := by field_simp [h1, h2]; ring
      exact (div_le_one (mul_pos hr1p hr2p)).mp hdiv
    have hsq : ∑' m : ℤ, (S1 m + S2 m) ^ 2 ≤ (r1 + r2) ^ 2 := by
      have hexp : ∑' m : ℤ, (S1 m + S2 m) ^ 2 =
          ∑' m : ℤ, (S1 m) ^ 2 + ∑' m : ℤ, (S2 m) ^ 2 + 2 * ∑' m : ℤ, S1 m * S2 m := by
        have h12 : Summable fun m : ℤ => (S1 m) ^ 2 + (S2 m) ^ 2 := hS1_sum.add hS2_sum
        calc ∑' m : ℤ, (S1 m + S2 m) ^ 2
            = ∑' m : ℤ, (((S1 m) ^ 2 + (S2 m) ^ 2) + 2 * (S1 m * S2 m)) := tsum_congr fun m => by ring
          _ = ∑' m : ℤ, ((S1 m) ^ 2 + (S2 m) ^ 2) + 2 * ∑' m : ℤ, S1 m * S2 m := by
              rw [h12.tsum_add (hprod_s.mul_left 2), tsum_mul_left]
          _ = _ := by rw [hS1_sum.tsum_add hS2_sum]
      rw [hexp]
      have hr1_sq : r1 ^ 2 = ∑' m : ℤ, (S1 m) ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
      have hr2_sq : r2 ^ 2 = ∑' m : ℤ, (S2 m) ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
      nlinarith [hcs, hr1_sq, hr2_sq]
    exact Real.sqrt_le_sqrt hsq |>.trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hS1_root : Real.sqrt (∑' m : ℤ, (S1 m) ^ 2) ≤ (∑' k : ℤ, |α k|) * nbs := by
    have hβ_eq : ∑' k : ℤ, (βs k) ^ 2 = ∑' j : ℕ, q p j ^ s * (b j) ^ 2 := by
      rw [← hβs_eq]; refine tsum_congr fun k => ?_
      simp only [βs, mul_pow, ← Real.rpow_mul_natCast (qInt_pos p k).le]; congr 2; ring
    rw [hβ_eq] at hS1_bd
    have hsq := Real.sqrt_le_sqrt hS1_bd
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (tsum_nonneg fun _ => abs_nonneg _)] at hsq
    exact hsq
  have hS2_root : Real.sqrt (∑' m : ℤ, (S2 m) ^ 2) ≤ (∑' k : ℤ, |β k|) * nas := by
    have hα_eq : ∑' k : ℤ, (αs k) ^ 2 = ∑' j : ℕ, q p j ^ s * (a j) ^ 2 := by
      rw [← hαs_eq]; refine tsum_congr fun k => ?_
      simp only [αs, mul_pow, ← Real.rpow_mul_natCast (qInt_pos p k).le]; congr 2; ring
    rw [hα_eq] at hS2_bd
    have hsq := Real.sqrt_le_sqrt hS2_bd
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (tsum_nonneg fun _ => abs_nonneg _)] at hsq
    exact hsq
  have hnat_le_z : ∑' m : ℕ, q p m ^ s * (cosConv a b m) ^ 2 ≤
      2 * ((2 : ℝ) ^ s) ^ 2 * ∑' m : ℤ, (S1 m + S2 m) ^ 2 := by
    calc ∑' m : ℕ, q p m ^ s * (cosConv a b m) ^ 2
        ≤ ∑' m : ℕ, 2 * ((2 : ℝ) ^ s) ^ 2 * (S1 m + S2 m) ^ 2 :=
          Summable.tsum_le_tsum hpt_nat hnat_sum ((hSsum_z.comp_injective Nat.cast_injective).mul_left _)
      _ = 2 * ((2 : ℝ) ^ s) ^ 2 * ∑' m : ℕ, (S1 m + S2 m) ^ 2 := tsum_mul_left
      _ ≤ 2 * ((2 : ℝ) ^ s) ^ 2 * ∑' m : ℤ, (S1 m + S2 m) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (hSsum_z.comp_injective Nat.cast_injective).tsum_le_tsum_of_inj
            (fun m : ℕ => (m : ℤ)) Nat.cast_injective (fun _ _ => sq_nonneg _) (fun _ => le_rfl) hSsum_z
  have hsqrt_nat := Real.sqrt_le_sqrt hnat_le_z
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hsqrt_nat
  have hA_nn : 0 ≤ Real.sqrt (∑' j : ℕ, (q p j)⁻¹) := Real.sqrt_nonneg _
  have hCeq : Real.sqrt 2 * (2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)) = CL := by simp [CL]; ring
  calc Real.sqrt (∑' m : ℕ, q p m ^ s * (cosConv a b m) ^ 2)
      ≤ Real.sqrt 2 * (2 : ℝ) ^ s * Real.sqrt (∑' m : ℤ, (S1 m + S2 m) ^ 2) := hsqrt_nat
    _ ≤ Real.sqrt 2 * (2 : ℝ) ^ s * ((∑' k : ℤ, |α k|) * nbs + (∑' k : ℤ, |β k|) * nas) := by
        apply mul_le_mul_of_nonneg_left (htri.trans (add_le_add hS1_root hS2_root)) (by positivity)
    _ ≤ Real.sqrt 2 * (2 : ℝ) ^ s *
          ((2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * na1) * nbs +
           (2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * nb1) * nas) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_right hα_l1_bd (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_right hβ_l1_bd (Real.sqrt_nonneg _))
    _ = (2 : ℝ) ^ s * CL * (na1 * nbs + nas * nb1) := by
        rw [← hCeq]; ring

/-- Sobolev algebra bound (3.2) for `specMul`: for `s ≥ 1`, `X^s` is a Banach algebra,
and for `0 ≤ s`, `‖specMul u v‖_s ≤ C(p, s) * (‖u‖_1 ‖v‖_s + ‖u‖_s ‖v‖_1)`. -/
theorem specMul_bound {p : Model} (hL : 0 < p.L) {s : ℝ} (hs : 0 ≤ s) (u v : X)
    (hus : Summable fun j : ℕ => q p j ^ (s - 1) * (u j) ^ 2)
    (hvs : Summable fun j : ℕ => q p j ^ (s - 1) * (v j) ^ 2) :
    let CL := 2 * Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)
    Summable (fun m : ℕ => q p m ^ s * (cosConv (coef p u) (coef p v) m) ^ 2) ∧
    (s ≥ 1 → Memℓp (fun m => Real.sqrt (q p m) * cosConv (coef p u) (coef p v) m) 2 ∧
      Summable (fun m : ℕ => q p m ^ (s - 1) * (specMul p u v m) ^ 2) ∧
      normS p s (specMul p u v) ≤ (2 : ℝ) ^ s * CL * (‖u‖ * normS p s v + normS p s u * ‖v‖)) := by
  intro CL
  have hcoef1 : ∀ w : X, ∀ j, q p j * (coef p w j) ^ 2 = (w j) ^ 2 := fun w j => by
    simp only [coef, div_pow, Real.sq_sqrt (q_pos p j).le]
    field_simp [(q_pos p j).ne']
  have hcoefs : ∀ w : X, ∀ j, q p j ^ s * (coef p w j) ^ 2 = q p j ^ (s - 1) * (w j) ^ 2 := fun w j => by
    simp only [coef, div_pow, Real.sq_sqrt (q_pos p j).le]
    rw [Real.rpow_sub_one (q_pos p j).ne']; ring
  have hu1 : Summable fun j : ℕ => q p j * (coef p u j) ^ 2 := by
    simpa [hcoef1] using summable_sq u
  have hv1 : Summable fun j : ℕ => q p j * (coef p v j) ^ 2 := by
    simpa [hcoef1] using summable_sq v
  have hus' : Summable fun j : ℕ => q p j ^ s * (coef p u j) ^ 2 := by
    simpa [hcoefs] using hus
  have hvs' : Summable fun j : ℕ => q p j ^ s * (coef p v j) ^ 2 := by
    simpa [hcoefs] using hvs
  obtain ⟨hsum, hbd⟩ := cosConv_weighted_bound hL hs hu1 hv1 hus' hvs'
  refine ⟨hsum, fun hs1 => ?_⟩
  have hmem : Memℓp (fun m => Real.sqrt (q p m) * cosConv (coef p u) (coef p v) m) 2 := by
    refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mpr ?_
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hsum
    rw [show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      mul_pow, Real.sq_sqrt (q_pos p m).le]
    have hq_le : q p m ≤ q p m ^ s := by
      conv_lhs => rw [← Real.rpow_one (q p m)]
      exact Real.rpow_le_rpow_of_exponent_le (q_ge_one p m) hs1
    exact mul_le_mul_of_nonneg_right hq_le (sq_nonneg _)
  have happly : ∀ m, specMul p u v m = Real.sqrt (q p m) * cosConv (coef p u) (coef p v) m := by
    intro m; simp [specMul, bundle, hmem]
  have hsp_eq : ∀ m, q p m ^ (s - 1) * (specMul p u v m) ^ 2 =
      q p m ^ s * (cosConv (coef p u) (coef p v) m) ^ 2 := fun m => by
    rw [happly m, mul_pow, Real.sq_sqrt (q_pos p m).le, Real.rpow_sub_one (q_pos p m).ne']
    have hqne : q p m ≠ 0 := (q_pos p m).ne'
    field_simp [hqne]
  refine ⟨hmem, hsum.congr fun m => (hsp_eq m).symm, ?_⟩
  simp only [normS, hsp_eq]
  have hn1 : ∀ w : X, Real.sqrt (∑' j : ℕ, q p j * (coef p w j) ^ 2) = ‖w‖ := fun w => by
    simp_rw [hcoef1 w, ← norm_sq_eq_tsum, Real.sqrt_sq (norm_nonneg w)]
  have hns : ∀ w : X, Real.sqrt (∑' j : ℕ, q p j ^ s * (coef p w j) ^ 2) =
      Real.sqrt (∑' j : ℕ, q p j ^ (s - 1) * (w j) ^ 2) := fun w => by simp_rw [hcoefs w]
  simpa [hn1 u, hn1 v, hns u, hns v] using hbd

/-- Triangle inequality for the spectral norm `normS p s`. -/
theorem normS_add_le (p : Model) (s : ℝ) {w1 w2 : X}
    (h1 : Summable fun j : ℕ => q p j ^ (s - 1) * (w1 j) ^ 2)
    (h2 : Summable fun j : ℕ => q p j ^ (s - 1) * (w2 j) ^ 2) :
    Summable (fun j : ℕ => q p j ^ (s - 1) * ((w1 + w2) j) ^ 2) ∧
    normS p s (w1 + w2) ≤ normS p s w1 + normS p s w2 := by
  have h12 : Summable fun j : ℕ => q p j ^ (s - 1) * ((w1 + w2) j) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _))
      (fun j => ?_) ((h1.add h2).mul_left 2)
    change q p j ^ (s - 1) * (w1 j + w2 j) ^ 2 ≤ _
    nlinarith [sq_nonneg (w1 j - w2 j), (q_rpow_pos p j (s - 1)).le]
  refine ⟨h12, ?_⟩
  set r1 := normS p s w1; set r2 := normS p s w2
  have hps : Summable fun j : ℕ => q p j ^ (s - 1) * (w1 j * w2 j) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
      have hq : 0 ≤ q p j ^ (s - 1) := (q_rpow_pos p j _).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq]
      have ham : |w1 j * w2 j| ≤ (1 / 2 : ℝ) * ((w1 j) ^ 2 + (w2 j) ^ 2) := by
        rw [abs_mul]; nlinarith [sq_nonneg (|w1 j| - |w2 j|), sq_abs (w1 j), sq_abs (w2 j)]
      nlinarith [hq, ham]) ((h1.add h2).mul_left (1 / 2)))
  have h1s : r1 ^ 2 = ∑' k : ℕ, q p k ^ (s - 1) * (w1 k) ^ 2 :=
    Real.sq_sqrt (tsum_nonneg fun k => mul_nonneg (q_rpow_pos p k _).le (sq_nonneg _))
  have h2s : r2 ^ 2 = ∑' k : ℕ, q p k ^ (s - 1) * (w2 k) ^ 2 :=
    Real.sq_sqrt (tsum_nonneg fun k => mul_nonneg (q_rpow_pos p k _).le (sq_nonneg _))
  have hcs : ∑' j : ℕ, q p j ^ (s - 1) * (w1 j * w2 j) ≤ r1 * r2 := by
    by_cases hz1 : r1 = 0
    · have hw1 : ∀ j, w1 j = 0 := fun j => by
        have hs0 : ∑' k, q p k ^ (s - 1) * (w1 k) ^ 2 = 0 := by rw [← h1s, hz1, zero_pow (by norm_num)]
        have hle : q p j ^ (s - 1) * (w1 j) ^ 2 ≤ 0 := by
          calc q p j ^ (s - 1) * (w1 j) ^ 2 ≤ ∑' k, q p k ^ (s - 1) * (w1 k) ^ 2 :=
                h1.le_tsum j fun k _ => mul_nonneg (q_rpow_pos p k _).le (sq_nonneg _)
            _ = 0 := hs0
        have heq := le_antisymm hle (mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _))
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left (q_rpow_pos p j _).ne')
      simp [hw1, hz1]
    by_cases hz2 : r2 = 0
    · have hw2 : ∀ j, w2 j = 0 := fun j => by
        have hs0 : ∑' k, q p k ^ (s - 1) * (w2 k) ^ 2 = 0 := by rw [← h2s, hz2, zero_pow (by norm_num)]
        have hle : q p j ^ (s - 1) * (w2 j) ^ 2 ≤ 0 := by
          calc q p j ^ (s - 1) * (w2 j) ^ 2 ≤ ∑' k, q p k ^ (s - 1) * (w2 k) ^ 2 :=
                h2.le_tsum j fun k _ => mul_nonneg (q_rpow_pos p k _).le (sq_nonneg _)
            _ = 0 := hs0
        have heq := le_antisymm hle (mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _))
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left (q_rpow_pos p j _).ne')
      simp [hw2, hz2]
    have hr1p : 0 < r1 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz1)
    have hr2p : 0 < r2 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz2)
    have hdiv : (∑' j : ℕ, q p j ^ (s - 1) * (w1 j * w2 j)) / (r1 * r2) ≤ 1 := by
      rw [← tsum_div_const]
      calc ∑' j : ℕ, q p j ^ (s - 1) * (w1 j * w2 j) / (r1 * r2)
          ≤ ∑' j : ℕ, (1 / 2 : ℝ) * (q p j ^ (s - 1) * (w1 j) ^ 2 / r1 ^ 2 +
              q p j ^ (s - 1) * (w2 j) ^ 2 / r2 ^ 2) :=
            Summable.tsum_le_tsum (fun j => by
              have hq : 0 ≤ q p j ^ (s - 1) := (q_rpow_pos p j _).le
              have hsq : 0 ≤ (w1 j / r1 - w2 j / r2) ^ 2 := sq_nonneg _
              have ham : (w1 j * w2 j) / (r1 * r2) ≤
                  (1 / 2 : ℝ) * ((w1 j) ^ 2 / r1 ^ 2 + (w2 j) ^ 2 / r2 ^ 2) := by
                nlinarith [hsq, show (w1 j / r1) ^ 2 = (w1 j) ^ 2 / r1 ^ 2 by ring,
                  show (w2 j / r2) ^ 2 = (w2 j) ^ 2 / r2 ^ 2 by ring,
                  show (w1 j / r1) * (w2 j / r2) = (w1 j * w2 j) / (r1 * r2) by ring]
              have := mul_le_mul_of_nonneg_left ham hq
              linarith [show q p j ^ (s - 1) * (w1 j * w2 j / (r1 * r2)) =
                q p j ^ (s - 1) * (w1 j * w2 j) / (r1 * r2) by ring,
                show q p j ^ (s - 1) * (1 / 2 * ((w1 j) ^ 2 / r1 ^ 2 + (w2 j) ^ 2 / r2 ^ 2)) =
                1 / 2 * (q p j ^ (s - 1) * (w1 j) ^ 2 / r1 ^ 2 +
                  q p j ^ (s - 1) * (w2 j) ^ 2 / r2 ^ 2) by ring])
              (hps.div_const _) (((h1.div_const _).add (h2.div_const _)).mul_left _)
        _ = 1 := by
            rw [tsum_mul_left, Summable.tsum_add (h1.div_const _) (h2.div_const _),
              tsum_div_const, tsum_div_const, ← h1s, ← h2s]
            field_simp [hz1, hz2]; ring
    exact (div_le_one (mul_pos hr1p hr2p)).mp hdiv
  have hexp : ∑' j : ℕ, q p j ^ (s - 1) * ((w1 + w2) j) ^ 2 =
      ∑' j : ℕ, q p j ^ (s - 1) * (w1 j) ^ 2 + ∑' j : ℕ, q p j ^ (s - 1) * (w2 j) ^ 2 +
        2 * ∑' j : ℕ, q p j ^ (s - 1) * (w1 j * w2 j) := by
    calc ∑' j : ℕ, q p j ^ (s - 1) * ((w1 + w2) j) ^ 2
        = ∑' j : ℕ, ((q p j ^ (s - 1) * (w1 j) ^ 2 + q p j ^ (s - 1) * (w2 j) ^ 2) +
            2 * (q p j ^ (s - 1) * (w1 j * w2 j))) := tsum_congr fun j => by
          change q p j ^ (s - 1) * (w1 j + w2 j) ^ 2 = _; ring
      _ = _ := by rw [(h1.add h2).tsum_add (hps.mul_left 2), h1.tsum_add h2, tsum_mul_left]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [hexp]; nlinarith [hcs, h1s, h2s]

/-- Tail product rule `(7.9a)`: for `n ≥ 2` and `u, v` in `X^s` (`s ≥ 1`), the `n`-tail of `u * v`
is controlled by the `⌊n / 2⌋`-tails of `u` and `v`. -/
theorem specMul_tail_half {p : Model} (hL : 0 < p.L) {s : ℝ} (hs1 : 1 ≤ s) {n : ℕ} (hn : 2 ≤ n) (u v : X)
    (hus : Summable fun j : ℕ => q p j ^ (s - 1) * (u j) ^ 2)
    (hvs : Summable fun j : ℕ => q p j ^ (s - 1) * (v j) ^ 2) :
    let m := n / 2
    let CL := 2 * Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)
    let C := (2 : ℝ) ^ s * CL
    normS p s (specMul p u v - proj n (specMul p u v)) ≤
      C * (‖u - proj m u‖ * normS p s v + normS p s (u - proj m u) * ‖v‖ +
           ‖proj m u‖ * normS p s (v - proj m v) + normS p s (proj m u) * ‖v - proj m v‖) := by
  intro m CL C
  have hn0 : n ≠ 0 := by omega
  have hm_pos : 0 < m := by omega
  have hsum_proj : ∀ w : X,
      Summable (fun j : ℕ => q p j ^ (s - 1) * (w j) ^ 2) →
      Summable (fun j : ℕ => q p j ^ (s - 1) * (proj m w j) ^ 2) ∧
      Summable (fun j : ℕ => q p j ^ (s - 1) * ((w - proj m w) j) ^ 2) := by
    intro w hw
    constructor
    · refine Summable.of_nonneg_of_le (fun j => mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _))
        (fun j => ?_) hw
      simp only [proj_apply, one_ne_zero, false_or]; split_ifs
      · exact le_rfl
      · simp; exact mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _)
    · refine Summable.of_nonneg_of_le (fun j => mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _))
        (fun j => ?_) hw
      change q p j ^ (s - 1) * (w j - proj m w j) ^ 2 ≤ _
      simp only [proj_apply, one_ne_zero, false_or]; split_ifs
      · simp; exact mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _)
      · simp
  obtain ⟨huL, huH⟩ := hsum_proj u hus
  obtain ⟨hvL, hvH⟩ := hsum_proj v hvs
  set uL := proj m u
  set uH := u - proj m u
  set vL := proj m v
  set vH := v - proj m v
  have hcoef_add : ∀ a b : X, ∀ j : ℕ, coef p (a + b) j = coef p a j + coef p b j := by
    intro a b j; simp [coef, add_div]
  have heven_add : ∀ f g : ℕ → ℝ, ∀ k : ℤ, evenCoef (fun j => f j + g j) k = evenCoef f k + evenCoef g k := by
    intro f g k; unfold evenCoef; split_ifs <;> ring
  have hconv_vanish : ∀ r : ℕ, n ≤ r → cosConv (coef p uL) (coef p vL) r = 0 := by
    intro r hr
    unfold cosConv evenConv
    have hzero : ∀ k : ℤ, evenCoef (coef p uL) k * evenCoef (coef p vL) ((r : ℤ) - k) = 0 := by
      intro k
      by_cases hk : k.natAbs < m
      · have hmk : ¬ ((r : ℤ) - k).natAbs < m := by omega
        have hv0 : evenCoef (coef p vL) ((r : ℤ) - k) = 0 := by
          unfold evenCoef
          have hne : (r : ℤ) - k ≠ 0 := by omega
          simp [hne, coef, vL, proj_apply, hm_pos.ne', hmk]
        simp [hv0]
      · have hu0 : evenCoef (coef p uL) k = 0 := by
          unfold evenCoef
          have hne : k ≠ 0 := by omega
          simp [hne, coef, uL, proj_apply, hm_pos.ne', hk]
        simp [hu0]
    simp [hzero]
  have hconv_eq : ∀ r : ℕ, n ≤ r →
      cosConv (coef p u) (coef p v) r =
        cosConv (coef p uH) (coef p v) r + cosConv (coef p uL) (coef p vH) r := by
    intro r hr
    have hsum_ab : ∀ a b : X, Summable (fun j : ℕ => q p j ^ (s - 1) * (a j) ^ 2) →
        Summable (fun j : ℕ => q p j ^ (s - 1) * (b j) ^ 2) →
        Summable fun k : ℤ => |evenCoef (coef p a) k| * |evenCoef (coef p b) ((r : ℤ) - k)| := by
      intro a b ha hb
      have h1 : ∀ w : X, Summable fun j : ℕ => q p j * (coef p w j) ^ 2 := fun w => by
        refine (summable_sq w).congr fun j => ?_
        simp only [coef, div_pow, Real.sq_sqrt (q_pos p j).le]; field_simp [(q_pos p j).ne']
      have hfa := summable_abs_evenCoef (tsum_abs_evenCoef_le_H1 hL (h1 a)).1
      have hgb : Summable fun k : ℤ => (evenCoef (coef p b) ((r : ℤ) - k)) ^ 2 := by
        refine (summable_evenCoef_sq ?_).comp_injective (fun x y h => by omega)
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) (summable_sq b)
        simp only [coef, div_pow, Real.sq_sqrt (q_pos p j).le]
        exact div_le_self (sq_nonneg _) (q_ge_one p j)
      set Fa := ∑' j : ℤ, |evenCoef (coef p a) j|
      refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (fun k => ?_) ((hfa.add (hgb.mul_left Fa)).mul_left (1 / 2))
      have hbd := hfa.le_tsum k (fun _ _ => abs_nonneg _)
      nlinarith [sq_nonneg (1 - |evenCoef (coef p b) ((r : ℤ) - k)|),
        abs_nonneg (evenCoef (coef p a) k), sq_abs (evenCoef (coef p b) ((r : ℤ) - k))]
    have hsplit1 : evenConv (evenCoef (coef p u)) (evenCoef (coef p v)) r =
        evenConv (evenCoef (coef p uH)) (evenCoef (coef p v)) r +
        evenConv (evenCoef (coef p uL)) (evenCoef (coef p v)) r := by
      unfold evenConv
      have hsH := hsum_ab uH v huH hvs
      have hsL := hsum_ab uL v huL hvs
      have hsH' : Summable fun k : ℤ => evenCoef (coef p uH) k * evenCoef (coef p v) ((r : ℤ) - k) :=
        Summable.of_norm (hsH.congr fun k => by rw [Real.norm_eq_abs, abs_mul])
      have hsL' : Summable fun k : ℤ => evenCoef (coef p uL) k * evenCoef (coef p v) ((r : ℤ) - k) :=
        Summable.of_norm (hsL.congr fun k => by rw [Real.norm_eq_abs, abs_mul])
      rw [← hsH'.tsum_add hsL']
      refine tsum_congr fun k => ?_
      have hu_eq : u = uH + uL := by simp [uH, uL]
      conv_lhs => rw [hu_eq]
      rw [show coef p (uH + uL) = fun j => coef p uH j + coef p uL j from funext (hcoef_add uH uL),
        heven_add, add_mul]
    have hsplit2 : evenConv (evenCoef (coef p uL)) (evenCoef (coef p v)) r =
        evenConv (evenCoef (coef p uL)) (evenCoef (coef p vH)) r +
        evenConv (evenCoef (coef p uL)) (evenCoef (coef p vL)) r := by
      unfold evenConv
      have hsH := hsum_ab uL vH huL hvH
      have hsL := hsum_ab uL vL huL hvL
      have hsH' : Summable fun k : ℤ => evenCoef (coef p uL) k * evenCoef (coef p vH) ((r : ℤ) - k) :=
        Summable.of_norm (hsH.congr fun k => by rw [Real.norm_eq_abs, abs_mul])
      have hsL' : Summable fun k : ℤ => evenCoef (coef p uL) k * evenCoef (coef p vL) ((r : ℤ) - k) :=
        Summable.of_norm (hsL.congr fun k => by rw [Real.norm_eq_abs, abs_mul])
      rw [← hsH'.tsum_add hsL']
      refine tsum_congr fun k => ?_
      have hv_eq : v = vH + vL := by simp [vH, vL]
      conv_lhs => rw [hv_eq]
      rw [show coef p (vH + vL) = fun j => coef p vH j + coef p vL j from funext (hcoef_add vH vL),
        heven_add, mul_add]
    have hvan : evenConv (evenCoef (coef p uL)) (evenCoef (coef p vL)) r = 0 := by
      have hv0 := hconv_vanish r hr
      unfold cosConv at hv0
      have hfac_ne : (if r = 0 then (1 : ℝ) else Real.sqrt 2) ≠ 0 := by split_ifs <;> positivity
      exact (mul_eq_zero.mp hv0).resolve_left hfac_ne
    unfold cosConv
    rw [hsplit1, hsplit2, hvan, add_zero, mul_add]
  have hmem_uv := ((specMul_bound hL (by linarith) u v hus hvs).2 hs1).1
  have hmem_1 := ((specMul_bound hL (by linarith) uH v huH hvs).2 hs1).1
  have hmem_2 := ((specMul_bound hL (by linarith) uL vH huL hvH).2 hs1).1
  have hsum_1 := ((specMul_bound hL (by linarith) uH v huH hvs).2 hs1).2.1
  have hsum_2 := ((specMul_bound hL (by linarith) uL vH huL hvH).2 hs1).2.1
  have hbd_1 := ((specMul_bound hL (by linarith) uH v huH hvs).2 hs1).2.2
  have hbd_2 := ((specMul_bound hL (by linarith) uL vH huL hvH).2 hs1).2.2
  have htail_eq : specMul p u v - proj n (specMul p u v) =
      (specMul p uH v + specMul p uL vH) - proj n (specMul p uH v + specMul p uL vH) := by
    ext r
    simp only [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, proj_apply, hn0, false_or]
    split_ifs with hlt
    · simp
    · have hge : n ≤ r := Nat.le_of_not_lt hlt
      simp only [specMul, bundle, hmem_uv, hmem_1, hmem_2, ↓reduceDIte, sub_zero]
      change Real.sqrt (q p r) * cosConv (coef p u) (coef p v) r =
        Real.sqrt (q p r) * cosConv (coef p uH) (coef p v) r +
        Real.sqrt (q p r) * cosConv (coef p uL) (coef p vH) r
      rw [hconv_eq r hge, mul_add]
  rw [htail_eq]
  have hproj_drop : ∀ w : X, Summable (fun j : ℕ => q p j ^ (s - 1) * (w j) ^ 2) →
      normS p s (w - proj n w) ≤ normS p s w := by
    intro w hw
    have hwH := (hsum_proj w hw).2
    refine Real.sqrt_le_sqrt (Summable.tsum_le_tsum (fun j => ?_) ?_ hw)
    · change q p j ^ (s - 1) * (w j - proj n w j) ^ 2 ≤ _
      simp only [proj_apply, hn0, false_or]; split_ifs
      · simp; exact mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _)
      · simp
    · refine Summable.of_nonneg_of_le (fun j => mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _))
        (fun j => ?_) hw
      change q p j ^ (s - 1) * (w j - proj n w j) ^ 2 ≤ _
      simp only [proj_apply, hn0, false_or]; split_ifs
      · simp; exact mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _)
      · simp
  have hsum_12 := (normS_add_le p s hsum_1 hsum_2).1
  have htri : normS p s (specMul p uH v + specMul p uL vH) ≤
      normS p s (specMul p uH v) + normS p s (specMul p uL vH) :=
    (normS_add_le p s hsum_1 hsum_2).2
  calc normS p s ((specMul p uH v + specMul p uL vH) - proj n (specMul p uH v + specMul p uL vH))
      ≤ normS p s (specMul p uH v + specMul p uL vH) := hproj_drop _ hsum_12
    _ ≤ normS p s (specMul p uH v) + normS p s (specMul p uL vH) := htri
    _ ≤ C * (‖uH‖ * normS p s v + normS p s uH * ‖v‖) +
        C * (‖uL‖ * normS p s vH + normS p s uL * ‖vH‖) := add_le_add hbd_1 hbd_2
    _ = C * (‖uH‖ * normS p s v + normS p s uH * ‖v‖ +
             ‖uL‖ * normS p s vH + normS p s uL * ‖vH‖) := by ring

/-- Also the exact `n = 1` tail product bound: `(I - P_1)(u * v)` vanishes when both are constant. -/
theorem specMul_tail_one {p : Model} (hL : 0 < p.L) {s : ℝ} (hs1 : 1 ≤ s) (u v : X)
    (hus : Summable fun j : ℕ => q p j ^ (s - 1) * (u j) ^ 2)
    (hvs : Summable fun j : ℕ => q p j ^ (s - 1) * (v j) ^ 2) :
    let CL := 2 * Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)
    let C := (2 : ℝ) ^ s * CL
    normS p s (specMul p u v - proj 1 (specMul p u v)) ≤
      C * (‖u - proj 1 u‖ * normS p s v + normS p s (u - proj 1 u) * ‖v‖ +
           ‖proj 1 u‖ * normS p s (v - proj 1 v) + normS p s (proj 1 u) * ‖v - proj 1 v‖) := by
  intro CL C
  have hsum_proj : ∀ w : X, Summable (fun j : ℕ => q p j ^ (s - 1) * (w j) ^ 2) →
      Summable (fun j : ℕ => q p j ^ (s - 1) * (proj 1 w j) ^ 2) ∧
      Summable (fun j : ℕ => q p j ^ (s - 1) * ((w - proj 1 w) j) ^ 2) := by
    intro w hw; constructor
    · refine Summable.of_nonneg_of_le (fun j => mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _))
        (fun j => ?_) hw
      simp only [proj_apply, one_ne_zero, false_or]; split_ifs
      · exact le_rfl
      · simp; exact mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _)
    · refine Summable.of_nonneg_of_le (fun j => mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _))
        (fun j => ?_) hw
      change q p j ^ (s - 1) * (w j - proj 1 w j) ^ 2 ≤ _
      simp only [proj_apply, one_ne_zero, false_or]; split_ifs
      · simp; exact mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _)
      · simp
  obtain ⟨huL, huH⟩ := hsum_proj u hus
  obtain ⟨hvL, hvH⟩ := hsum_proj v hvs
  set uL := proj 1 u; set uH := u - proj 1 u
  set vL := proj 1 v; set vH := v - proj 1 v
  have hconv_eq : ∀ r : ℕ, 1 ≤ r →
      cosConv (coef p u) (coef p v) r =
        cosConv (coef p uH) (coef p v) r + cosConv (coef p uL) (coef p vH) r := by
    intro r hr
    have hsum_ab : ∀ a b : X, Summable fun k : ℤ => |evenCoef (coef p a) k| * |evenCoef (coef p b) ((r : ℤ) - k)| := by
      intro a b
      have h1 : Summable fun j : ℕ => q p j * (coef p a j) ^ 2 := by
        refine (summable_sq a).congr fun j => ?_
        simp only [coef, div_pow, Real.sq_sqrt (q_pos p j).le]; field_simp [(q_pos p j).ne']
      have hfa := summable_abs_evenCoef (tsum_abs_evenCoef_le_H1 hL h1).1
      have hgb : Summable fun k : ℤ => (evenCoef (coef p b) ((r : ℤ) - k)) ^ 2 := by
        refine (summable_evenCoef_sq ?_).comp_injective (fun x y h => by omega)
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) (summable_sq b)
        simp only [coef, div_pow, Real.sq_sqrt (q_pos p j).le]
        exact div_le_self (sq_nonneg _) (q_ge_one p j)
      set Fa := ∑' j : ℤ, |evenCoef (coef p a) j|
      refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (fun k => ?_) ((hfa.add (hgb.mul_left Fa)).mul_left (1 / 2))
      have hbd := hfa.le_tsum k (fun _ _ => abs_nonneg _)
      nlinarith [sq_nonneg (1 - |evenCoef (coef p b) ((r : ℤ) - k)|),
        abs_nonneg (evenCoef (coef p a) k), sq_abs (evenCoef (coef p b) ((r : ℤ) - k))]
    have hvan : evenConv (evenCoef (coef p uL)) (evenCoef (coef p vL)) r = 0 := by
      unfold evenConv
      have hzero : ∀ k : ℤ, evenCoef (coef p uL) k * evenCoef (coef p vL) ((r : ℤ) - k) = 0 := by
        intro k
        by_cases hk : k = 0
        · subst hk
          simp [evenCoef, coef, vL, proj_apply, show r ≠ 0 by omega, show ¬ r < 1 by omega]
        · have hkpos : ¬ k.natAbs < 1 := by omega
          simp [evenCoef, hk, coef, uL, proj_apply, hkpos]
      simp [hzero]
    have hsplit1 : evenConv (evenCoef (coef p u)) (evenCoef (coef p v)) r =
        evenConv (evenCoef (coef p uH)) (evenCoef (coef p v)) r +
        evenConv (evenCoef (coef p uL)) (evenCoef (coef p v)) r := by
      unfold evenConv
      rw [← (Summable.of_norm ((hsum_ab uH v).congr fun k => by rw [Real.norm_eq_abs, abs_mul])).tsum_add
        (Summable.of_norm ((hsum_ab uL v).congr fun k => by rw [Real.norm_eq_abs, abs_mul]))]
      refine tsum_congr fun k => ?_
      have he : evenCoef (coef p u) k = evenCoef (coef p uH) k + evenCoef (coef p uL) k := by
        unfold evenCoef; split_ifs <;> simp [coef, uH, uL] <;> ring
      rw [he, add_mul]
    have hsplit2 : evenConv (evenCoef (coef p uL)) (evenCoef (coef p v)) r =
        evenConv (evenCoef (coef p uL)) (evenCoef (coef p vH)) r +
        evenConv (evenCoef (coef p uL)) (evenCoef (coef p vL)) r := by
      unfold evenConv
      rw [← (Summable.of_norm ((hsum_ab uL vH).congr fun k => by rw [Real.norm_eq_abs, abs_mul])).tsum_add
        (Summable.of_norm ((hsum_ab uL vL).congr fun k => by rw [Real.norm_eq_abs, abs_mul]))]
      refine tsum_congr fun k => ?_
      have he : evenCoef (coef p v) ((r : ℤ) - k) =
          evenCoef (coef p vH) ((r : ℤ) - k) + evenCoef (coef p vL) ((r : ℤ) - k) := by
        unfold evenCoef; split_ifs <;> simp [coef, vH, vL] <;> ring
      rw [he, mul_add]
    unfold cosConv; rw [hsplit1, hsplit2, hvan, add_zero, mul_add]
  have hmem_uv := ((specMul_bound hL (by linarith) u v hus hvs).2 hs1).1
  have hmem_1 := ((specMul_bound hL (by linarith) uH v huH hvs).2 hs1).1
  have hmem_2 := ((specMul_bound hL (by linarith) uL vH huL hvH).2 hs1).1
  have hsum_1 := ((specMul_bound hL (by linarith) uH v huH hvs).2 hs1).2.1
  have hsum_2 := ((specMul_bound hL (by linarith) uL vH huL hvH).2 hs1).2.1
  have hbd_1 := ((specMul_bound hL (by linarith) uH v huH hvs).2 hs1).2.2
  have hbd_2 := ((specMul_bound hL (by linarith) uL vH huL hvH).2 hs1).2.2
  have htail_eq : specMul p u v - proj 1 (specMul p u v) =
      (specMul p uH v + specMul p uL vH) - proj 1 (specMul p uH v + specMul p uL vH) := by
    ext r
    simp only [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, proj_apply, one_ne_zero, false_or]
    split_ifs with hlt
    · simp
    · simp only [specMul, bundle, hmem_uv, hmem_1, hmem_2, ↓reduceDIte, sub_zero]
      change Real.sqrt (q p r) * cosConv (coef p u) (coef p v) r =
        Real.sqrt (q p r) * cosConv (coef p uH) (coef p v) r +
        Real.sqrt (q p r) * cosConv (coef p uL) (coef p vH) r
      rw [hconv_eq r (Nat.le_of_not_lt hlt), mul_add]
  rw [htail_eq]
  have hsum_12 := (normS_add_le p s hsum_1 hsum_2).1
  have hdrop : normS p s ((specMul p uH v + specMul p uL vH) - proj 1 (specMul p uH v + specMul p uL vH)) ≤
      normS p s (specMul p uH v + specMul p uL vH) := by
    refine Real.sqrt_le_sqrt (Summable.tsum_le_tsum (fun j => ?_) ?_ hsum_12)
    · change q p j ^ (s - 1) * (_ - proj 1 _ j) ^ 2 ≤ _
      simp only [proj_apply, one_ne_zero, false_or]; split_ifs
      · simp; exact mul_nonneg (q_rpow_pos p j _).le (sq_nonneg _)
      · simp
    · exact (hsum_proj _ hsum_12).2
  have htri : normS p s (specMul p uH v + specMul p uL vH) ≤
      normS p s (specMul p uH v) + normS p s (specMul p uL vH) :=
    (normS_add_le p s hsum_1 hsum_2).2
  calc normS p s ((specMul p uH v + specMul p uL vH) - proj 1 (specMul p uH v + specMul p uL vH))
      ≤ normS p s (specMul p uH v + specMul p uL vH) := hdrop
    _ ≤ normS p s (specMul p uH v) + normS p s (specMul p uL vH) := htri
    _ ≤ C * (‖uH‖ * normS p s v + normS p s uH * ‖v‖) +
        C * (‖uL‖ * normS p s vH + normS p s uL * ‖vH‖) := add_le_add hbd_1 hbd_2
    _ = C * (‖uH‖ * normS p s v + normS p s uH * ‖v‖ +
             ‖uL‖ * normS p s vH + normS p s uL * ‖vH‖) := by ring

end FoldExit.Spectral
