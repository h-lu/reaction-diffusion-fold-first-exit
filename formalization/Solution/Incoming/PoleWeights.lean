module

public import Solution.Incoming.HeatChange

@[expose] public section

/-! # Scalar primitives for the regularized slow equation -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {n : ℕ} {s t u T L M B R d : ℝ} {a q : X} {P f : ℝ → X}

lemma logWeight_mono {r : ℝ} (hd : 0 < d) (hdr : d ≤ r) (hr : r ≤ 1) :
    logWeight r ≤ logWeight d := by
  rw [logWeight,logWeight,abs_of_nonpos (Real.log_nonpos (hd.trans_le hdr).le hr),
    abs_of_nonpos (Real.log_nonpos hd.le (hdr.trans hr))]
  exact add_le_add le_rfl (neg_le_neg (Real.log_le_log hd hdr))

lemma pole_weight (hst : s ≤ t) (ht : t < T) :
    IntervalIntegrable (fun x => (T-x)⁻¹) volume s t ∧
    (∫ x in s..t, (T-x)⁻¹) = Real.log (T-s) - Real.log (T-t) := by
  have hp : ∀ x ∈ Icc s t, 0 < T-x := fun _ hx => sub_pos.mpr (hx.2.trans_lt ht)
  have hi : IntervalIntegrable (fun x => (T-x)⁻¹) volume s t :=
    ((continuousOn_const.sub continuousOn_id).inv₀
      fun x hx => (hp x hx).ne').intervalIntegrable_of_Icc hst
  refine ⟨hi,?_⟩
  rw [← neg_sub_neg (Real.log (T-t)) (Real.log (T-s))]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -Real.log (T-x))
  · intro x hx
    rw [uIcc_of_le hst] at hx
    exact (((hasDerivAt_id' x).const_sub T).log (hp x hx).ne').neg.congr_deriv (by ring)
  exact hi

lemma weighted_pole (hst : s ≤ t) (ht : t < T) :
    IntervalIntegrable (fun x => (T-x)⁻¹ * (Real.sqrt (T-x))⁻¹) volume s t ∧
    (∫ x in s..t, (T-x)⁻¹ * (Real.sqrt (T-x))⁻¹) ≤ 2 / Real.sqrt (T-t) := by
  have hp : ∀ x ∈ Icc s t, 0 < T-x := fun _ hx => sub_pos.mpr (hx.2.trans_lt ht)
  have hc : ContinuousOn (fun x => T-x) (Icc s t) := by fun_prop
  have hi : IntervalIntegrable (fun x => (T-x)⁻¹ * (Real.sqrt (T-x))⁻¹) volume s t :=
    ((hc.inv₀ (fun _ hx => (hp _ hx).ne')).mul
    (hc.sqrt.inv₀ fun _ hx => (Real.sqrt_pos.mpr (hp _ hx)).ne')).intervalIntegrable_of_Icc hst
  refine ⟨hi,?_⟩
  have he : (∫ x in s..t, (T-x)⁻¹ * (Real.sqrt (T-x))⁻¹) =
      2 * (Real.sqrt (T-t))⁻¹ - 2 * (Real.sqrt (T-s))⁻¹ := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => 2 * (Real.sqrt (T-x))⁻¹)
    · intro x hx
      rw [uIcc_of_le hst] at hx
      have h := hp x hx
      refine (((((hasDerivAt_id' x).const_sub T).sqrt h.ne').inv
        (Real.sqrt_pos.mpr h).ne').const_mul 2).congr_deriv ?_
      rw [Real.sq_sqrt h.le]
      field_simp
    exact hi
  rw [he,div_eq_mul_inv]
  exact sub_le_self _ (by positivity)

def logPrimitive (r : ℝ) := 2 * Real.sqrt r * (3 - Real.log r)

lemma logPrimitive_deriv {x : ℝ} (hx : x < T) (h1 : T-x ≤ 1) :
    HasDerivAt (fun r => -logPrimitive (T-r))
      (logWeight (T-x) / Real.sqrt (T-x)) x := by
  have h := sub_pos.mpr hx
  have hd := (hasDerivAt_id' x).const_sub T
  refine ((((hd.sqrt h.ne').const_mul 2).mul ((hd.log h.ne').const_sub 3)).neg).congr_deriv ?_
  rw [logWeight,abs_of_nonpos (Real.log_nonpos h.le h1)]
  have hs := Real.sqrt_pos.mpr h
  field_simp
  nlinarith only [Real.sq_sqrt h.le]

lemma log_weighted_half (hst : s ≤ t) (ht : t < T) (hs : T-s ≤ 1) :
    IntervalIntegrable (fun x => logWeight (T-x) / Real.sqrt (T-x)) volume s t ∧
    (∫ x in s..t, logWeight (T-x) / Real.sqrt (T-x)) ≤ 6 * Real.sqrt (T-s) * logWeight (T-s) := by
  have hp : ∀ x ∈ Icc s t, 0 < T-x := fun _ hx => sub_pos.mpr (hx.2.trans_lt ht)
  have hc : ContinuousOn (fun x => T-x) (Icc s t) := by fun_prop
  have hi : IntervalIntegrable (fun x => logWeight (T-x) / Real.sqrt (T-x)) volume s t :=
    ((continuousOn_const.add (hc.log (fun _ hx => (hp _ hx).ne')).abs).div
      hc.sqrt (fun _ hx => (Real.sqrt_pos.mpr (hp _ hx)).ne')).intervalIntegrable_of_Icc hst
  have he : (∫ x in s..t, logWeight (T-x) / Real.sqrt (T-x)) =
      -logPrimitive (T-t) - -logPrimitive (T-s) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -logPrimitive (T-x)) _ hi
    intro x hx
    rw [uIcc_of_le hst] at hx
    exact logPrimitive_deriv (hx.2.trans_lt ht) ((sub_le_sub_left hx.1 _).trans hs)
  have h₁ := Real.log_nonpos (sub_pos.mpr ht).le ((sub_le_sub_left hst _).trans hs)
  have h₂ : 0 ≤ logPrimitive (T-t) :=
    mul_nonneg (by positivity) (by linarith only [h₁])
  refine ⟨hi,?_⟩
  rw [he,neg_sub_neg]
  refine (sub_le_self _ h₂).trans ?_
  unfold logPrimitive logWeight
  linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (T-s)))
    (Real.sqrt_nonneg (T-s)),mul_nonneg (Real.sqrt_nonneg (T-s)) (abs_nonneg (Real.log (T-s)))]

end FoldExit.Incoming
