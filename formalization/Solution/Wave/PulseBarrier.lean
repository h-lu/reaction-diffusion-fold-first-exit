module

public import Solution.Wave.PulseSpeed

@[expose] public section

/-! # Propagation of the signed mean shift by a strict subsolution -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wave
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate MeasureTheory
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t s T C c K E : ℝ} {n k : ℕ} {x y : Input} {m : Family} {z z' : Contact}
    {r r' : Run} {v w : X} {u u' f g : ℝ → X} {d : ℝ → ℝ}
variable {R L M a b δ α l σ : ℝ} {u₀ v₀ : X}
variable {A : ℝ} {F H : ℝ → ℝ}

lemma strict_comparison {D : ℝ → ℝ} (ht : 0 ≤ t) (hc : ContinuousOn F (Icc 0 t))
    (hi : H 0 < F 0) (hh : ∀ s ∈ Icc 0 t, HasDerivAt H (D s) s)
    (hd : ∀ s ∈ Ioc 0 t, H s = F s →
      ∃ d, HasDerivWithinAt F d (Iic s) s ∧ D s < d) :
    H t < F t := by
  by_contra! h
  have hh' : ContinuousOn H (Icc 0 t) := fun s hs => (hh s hs).continuousAt.continuousWithinAt
  obtain ⟨s,hs,he,hb⟩ := first_level ht (hh'.sub hc) (show H 0 - F 0 < 0 by linarith)
    (sub_nonneg.mpr h)
  have he' : H s = F s := sub_eq_zero.mp he
  obtain ⟨d,hf,hd'⟩ := hd s hs he'
  have hl := left_contact (L := 0) (hh s (Ioc_subset_Icc_self hs)).hasDerivWithinAt hf he' (by
    filter_upwards [Ioo_mem_nhdsLT hs.1] with y hy
    rw [zero_mul,add_zero]
    exact (sub_neg.mp (hb y ⟨hy.1.le,hy.2⟩)).le)
  exact hd'.not_ge (by simpa using hl)

def gain (M A L t : ℝ) := A^2/(16*L) * Real.exp (-M*t) * (1-Real.exp (-(2*L)*t))
def cost (M C A L t : ℝ) := (C+1)*(A/L)^2 * Real.exp (2*M*t)
def barrier (M C A L t : ℝ) := gain M A L t - cost M C A L t
def barrierSlope (M C A L t : ℝ) := A^2/8 * Real.exp (-M*t) * Real.exp (-(2*L)*t)
  - M*gain M A L t - 2*M*cost M C A L t

lemma barrier_deriv (hL : 0 < L) (M C A t : ℝ) :
    HasDerivAt (barrier M C A L) (barrierSlope M C A L t) t := by
  have he (a : ℝ) : HasDerivAt (fun x => Real.exp (a*x)) (Real.exp (a*t)*a) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul a).exp
  have hd := ((((he (-M)).const_mul (A^2/(16*L))).mul
    ((he (-(2*L))).const_sub 1))).sub ((he (2*M)).const_mul ((C+1)*(A/L)^2))
  apply hd.congr_deriv
  unfold barrierSlope gain cost
  field_simp
  ring

lemma barrier_strict (hM : 1 ≤ M) (hC : 0 ≤ C) (hA : 0 < A) (hL : 0 < L) (ht : 0 ≤ t) :
    barrierSlope M C A L t <
      A^2/8 * Real.exp (-(2*L)*t) - C*(A/L)^2 - M * |barrier M C A L t| := by
  have hm := zero_le_one.trans hM
  have h₁ : 0 ≤ gain M A L t := by
    have hu := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0 ≤ 2*L)) ht))
    exact mul_nonneg (by positivity) hu
  have h₂ : 0 ≤ cost M C A L t := by unfold cost; positivity
  have hc : C*(A/L)^2 < M*cost M C A L t := by
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left h₂ hM)
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 2*M*t)) :
      (C+1)*(A/L)^2 ≤ cost M C A L t)
    exact mul_lt_mul_of_pos_right (lt_add_one C) (by positivity)
  have hg : |barrier M C A L t| ≤ gain M A L t + cost M C A L t := by
    simpa only [barrier,abs_of_nonneg h₁,abs_of_nonneg h₂] using abs_sub (gain M A L t) (cost M C A L t)
  have hf : A^2/8 * Real.exp (-M*t) ≤ A^2/8 :=
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) ht))
  unfold barrierSlope
  linarith only [hc,mul_le_mul_of_nonneg_left hg hm,
    mul_le_mul_of_nonneg_right hf (Real.exp_pos (-(2*L)*t)).le]

end FoldExit.Wave
