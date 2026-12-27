module

public import Solution.Kernel.FutureIntegral

public section

/-! # Exponential domination uniform in the length of the time interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kernel
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Recovery MeasureTheory
variable {p : Model} {s t T a b c d L γ ε τ K C M r z : ℝ} {u v w : X}
  {U V W f g : ℝ → X} {A B D : ℝ → X →L[ℝ] X}
  {i j k : ℕ} {x y e h : ℕ → ℝ} {ξ η : ℕ → X} {α β : ℕ → ℝ → X →L[ℝ] X}

lemma observed_decay (ha : Stable γ A) (hb : Observer K B)
    (p : Model) (ht : 0 ≤ t) (hv : ‖v‖ ≤ C) :
    ‖B t (evolution p A v t)‖ ≤ Real.exp (-(γ/2)*t)*(K*C) := by
  refine (hb.bound _ _).trans ?_
  rw [mul_left_comm _ K]
  exact mul_le_mul_of_nonneg_left ((ha.decay _ ht _).trans
    (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)) hb.nonneg

lemma future_integrable (ha : Stable γ A) (hb : Observer K B) (p : Model) (u : X) :
    IntegrableOn (fun t => B t (evolution p A u t)) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (half_pos ha.pos)) 0).mul_const (K*‖u‖)).mono'
    (hb.apply continuous_id (evolution_cont p ha.cont u)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => observed_decay ha hb p ht.le le_rfl)

lemma injected_le (ha : Stable γ A) (hb : Observer K B) (p : Model) (u : X) (ht : s ≤ T) :
    ‖injected p A B s T u‖ ≤ (2/γ*K)*‖u‖ := by
  rw [partial_eq p A B u ht,partialFuture,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr ht)]
  have hi : Continuous (fun t => Real.exp (-(γ/2)*t)*(K*‖u‖)) := by fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le (sub_nonneg.mpr ht)
    (ae_of_all _ (fun _ hx => observed_decay (ha.shift s) (hb.shift s) p hx.1.le le_rfl))
    (hi.intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_mul_const,mul_assoc]
  exact mul_le_mul_of_nonneg_right ((int_exp_neg_le (half_pos ha.pos)).trans_eq (by ring))
    (mul_nonneg hb.nonneg (norm_nonneg _))

lemma continuous_injected (ha : Stable γ A) (hb : Observer K B) (p : Model)
    (hf : Continuous f) (T : ℝ) : Continuous (fun s => injected p A B s T (f s)) := by
  have hc : Continuous (Function.uncurry (fun s t => B t (applyAt p A s t (f s)))) :=
    hb.apply continuous_snd (ha.continuous_applyAt p continuous_fst continuous_snd
      (hf.comp continuous_fst))
  simp only [injected]
  simp_rw [intervalIntegral.integral_symm (a:=T)]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀:=T) hc continuous_id).neg

end FoldExit.Kernel
