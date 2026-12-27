module

public import Solution.Wave.PulseBarrier

@[expose] public section

/-! # Lower bound for the subsolution away from the initial instant -/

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

def scaleFactor (M T : ℝ) := Real.exp (-M*T)/64

def threshold (M T C : ℝ) := (C+1)*Real.exp (2*M*T)/scaleFactor M T

lemma scaleFactor_pos (M T : ℝ) : 0 < scaleFactor M T := by unfold scaleFactor; positivity

lemma gain_lower (hM : 1 ≤ M) (hL : 0 < L) (ht : t ≤ T) (hs : 1 ≤ L*t) :
    2*(scaleFactor M T*(A^2/L)) ≤ gain M A L t := by
  have hm := zero_le_one.trans hM
  have hx : Real.exp (-M*T) ≤ Real.exp (-M*t) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hm))
  have he : 1/2 ≤ 1-Real.exp (-(2*L)*t) := by
    rw [neg_mul,Real.exp_neg]
    have ht' : 2 ≤ Real.exp (2*L*t) :=
      le_trans (by linarith only [hs]) (Real.add_one_le_exp _)
    have h' := one_div_le_one_div_of_le two_pos ht'
    rw [one_div (Real.exp _)] at h'
    linarith only [h']
  unfold gain scaleFactor
  refine le_trans (b := A^2/(16*L) * Real.exp (-M*T) * (1/2)) ?_
    (mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity)) he (by norm_num) (by positivity))
  exact le_of_eq (by ring)

lemma cost_upper (hM : 1 ≤ M) (hC : 0 ≤ C) (hL : 0 < L) (ht : t ≤ T)
    (hl : threshold M T C ≤ L) :
    cost M C A L t ≤ scaleFactor M T*(A^2/L) := by
  have hm := zero_le_one.trans hM
  have hc := (div_le_iff₀ (scaleFactor_pos M T)).mp hl
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*M))
  have hce := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C+1)).trans hc
  unfold cost
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hce (sq_nonneg (A/L))).trans_eq ?_
  field_simp

lemma signed_gain (hM : 1 ≤ M) (hC : 0 ≤ C) (hA : 0 < A) (hL : 0 < L)
    (ht : t ∈ Icc 0 T) (hs : 1 ≤ L*t) (hl : threshold M T C ≤ L)
    (hc : ContinuousOn F (Icc 0 t)) (hi : F 0 = 0)
    (hd : ∀ s ∈ Ioc 0 t, ∃ d, HasDerivWithinAt F d (Iic s) s ∧
      A^2/8 * Real.exp (-(2*L)*s) - C*(A/L)^2 - M * |F s| ≤ d) :
    scaleFactor M T*(A^2/L) ≤ F t := by
  have h0 : barrier M C A L 0 < F 0 := by
    simp only [hi,barrier,gain,cost,mul_zero,Real.exp_zero,sub_self,zero_sub,mul_one,neg_lt_zero]
    positivity
  have hh : barrier M C A L t < F t := by
    refine strict_comparison ht.1 hc h0 (fun s _ => barrier_deriv hL M C A s) ?_
    intro s hs he
    obtain ⟨d,hd',h'⟩ := hd s hs
    rw [← he] at h'
    exact ⟨d,hd',(barrier_strict hM hC hA hL hs.1.le).trans_le h'⟩
  unfold barrier at hh
  linarith only [hh,gain_lower (A := A) hM hL ht.2 hs,cost_upper (A := A) hM hC hL ht.2 hl]

end FoldExit.Wave
