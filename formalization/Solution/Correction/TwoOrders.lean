module

public import Solution.Correction.SlowEquations

@[expose] public section

/-! # Two derivative losses on the same spectral coordinate space -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
variable {H : Patch h}

lemma lower_lift (p : Model) (k j : ℕ) (u : X) (C : ℝ) :
    Sob p (k+j) (lower p j u) C ↔ Sob p k u C := by
  have he (N : ℕ) : weights p N (k+j) (lower p j u) = weights p N k u := by
    unfold weights
    apply Finset.sum_congr rfl
    intro i _
    have hp := q_pos p i
    rw [lower_apply,div_pow,Real.sq_sqrt (by positivity),pow_add]
    field_simp
  exact ⟨fun h => ⟨h.nn,fun N => (he N).symm.trans_le (h.finite N)⟩,
    fun h => ⟨h.nn,fun N => (he N).trans_le (h.finite N)⟩⟩

lemma lower_low (p : Model) (hk : k ≤ j) (u : X) (C : ℝ) :
    Sob p k (lower p j u) C ↔ ‖lower p (j-k) u‖ ≤ C := by
  have he : lower p j u = lower p k (lower p (j-k) u) := by rw [← lower_add,Nat.add_sub_of_le hk]
  rw [he,← sob_zero]
  exact (by simpa only [zero_add] using lower_lift p 0 k (lower p (j-k) u) C)

abbrev shifted (p : Model) (k : ℕ) (u : X) (C : ℝ) := Sob p k (lower p 2 u) C

lemma shifted_of (hu : Sob p k u C) : shifted p k u C :=
  ((lower_lift p k 2 _ _).mpr hu).drop (Nat.le_add_right _ _)

lemma shifted_product (hL : 0 < p.L) (hu : Sob p k u A) (hv : shifted p k v C) :
    shifted p k (specMul p u v) (cost p k*A*C) := by
  rcases le_or_gt k 2 with hk|hk
  · apply (lower_low p hk _ _).mpr
    exact (product_bound hL hu (by omega : 2-k ≤ k+2) v).trans
      (mul_le_mul_of_nonneg_left ((lower_low p hk _ _).mp hv)
        (mul_nonneg (cost_pos _ _).le hu.nn))
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hk.le
  apply (lower_lift p l 2 _ _).mpr
  have hi : l ≤ l+2 := Nat.le_add_right _ _
  exact (sob_product hL (hu.drop hi) ((lower_lift p l 2 _ _).mp hv)).mono
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cost_le p hi) hu.nn) hv.nn)

lemma shifted_test (hv : shifted p k v C) (u : X) :
    |∑' i, coef p u i * coef p v i| ≤ ‖lower p k u‖*C := by
  obtain ⟨y,hy,he⟩ := sob_range hv
  simp_rw [mul_comm (coef p u _)]
  rw [L2Inner_eq_inner_invQ,← lower_two,← he,real_inner_comm]
  have hh : inner ℝ u (lower p k y) = inner ℝ (lower p k u) y := by
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    change lower p k y i*u i = y i*lower p k u i
    rw [lower_apply,lower_apply]
    ring
  rw [hh]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

end FoldExit.Correction
