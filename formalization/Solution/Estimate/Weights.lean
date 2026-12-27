module

public import Solution.Estimate.SumNorm

public section

/-! # The powers and logarithmic weight on the entire parameter interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Estimate
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {D : Box} {n k j d : ℕ} {m : Family} {x y : Input}
    {u v w : Exit} {α β s t c C e E r K L M : ℝ} {a b : Terms} {A : Airy} {F : ℕ → Input → Exit}

lemma eta_sq (he : 0 < e) : η e^2 = e^(2/3:ℝ) := by
  rw [η,← Real.rpow_mul_natCast he.le]
  norm_num

lemma log_nonneg (he : e ∈ Ioc (0:ℝ) 1) : 0 ≤ e*ell e := by
  have he' := Inner.eta_positive he.1
  have h : η e ≤ 1 := Real.rpow_le_one he.1.le he.2 (by norm_num)
  exact mul_nonneg he.1.le (Real.log_nonneg ((one_le_div he').mpr h))

lemma weight_order (he : e ∈ Ioc (0:ℝ) 1) :
    e^(17/16:ℝ) ≤ e ∧ e ≤ η e^2 := by
  rw [eta_sq he.1]
  have hu := fun {x y : ℝ} (h : y ≤ x) =>
    Real.rpow_le_rpow_of_exponent_ge he.1 he.2 h
  constructor
  · simpa using hu (by norm_num : (1:ℝ) ≤ 17/16)
  simpa using hu (by norm_num : (2/3:ℝ) ≤ 1)

lemma rate_pos (p : Model) (n d : ℕ) : 0 < rate p n d :=
  one_div_pos.mpr (pow_pos (q_pos _ _) _)

lemma resolution_ge (p : Model) (n d : ℕ) (he : 0 ≤ e) :
    rate p n d ≤ resolution p n d e :=
  le_add_of_nonneg_right (div_nonneg he (pow_pos (q_pos _ _) _).le)

lemma resolution_pos (p : Model) (n d : ℕ) (he : 0 ≤ e) : 0 < resolution p n d e :=
  (rate_pos p n d).trans_le (resolution_ge p n d he)

lemma eta_tendsto : Tendsto (fun e => η e^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : ContinuousAt η 0 := Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
  have he : η 0 = 0 := Real.zero_rpow (by norm_num)
  simpa only [he,zero_pow (by decide : 2 ≠ 0)] using
    (ht.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).pow 2

end FoldExit.Estimate
