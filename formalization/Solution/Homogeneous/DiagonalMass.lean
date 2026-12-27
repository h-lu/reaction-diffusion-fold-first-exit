module

public import Solution.Homogeneous.FlatCoefficient
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Integrability and uniform primitive bound for diagonal coefficients -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Homogeneous
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
open FoldExit.Sensitivity FoldExit.Correction
variable {W : Domain ip B m}
open FoldExit.Tails

def multiplier (p : Model) (G : ℝ → X →L[ℝ] X) (j : ℕ) (t : ℝ) :=
  Real.exp ((∫ s in (0:ℝ)..t, diagonal G j s)-μ p j*t)

lemma multiplier_pos (p : Model) (G : ℝ → X →L[ℝ] X) (j : ℕ) (t : ℝ) :
    0 < multiplier p G j t := Real.exp_pos _

lemma diagonal_cont (h : Generator T K G) (j : ℕ) :
    ContinuousOn (diagonal G j) (Ico 0 T) :=
  (coordCLM j).continuous.comp_continuousOn (h.cont.clm_apply (continuousOn_const (c:=axis j)))

lemma diagonal_bound (h : Generator T K G) (ht : t ∈ Ico 0 T) (j : ℕ) :
    ‖diagonal G j t‖ ≤ K*(Real.sqrt (T-t))⁻¹ := by
  have hb := h.bound t ht (axis j)
  rw [axis_norm,mul_one] at hb
  exact (lp.norm_apply_le_norm (by norm_num) _ j).trans hb

lemma diagonal_integrable (h : Generator T K G) (j : ℕ) :
    IntervalIntegrable (diagonal G j) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le h.time.1.le]
  have hi := ((half_weight h.time.1.le le_rfl).1.const_mul K)
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le h.time.1.le] at hi
  exact hi.mono' ((diagonal_cont h j).aestronglyMeasurable measurableSet_Ico)
    (ae_restrict_of_forall_mem measurableSet_Ico fun _ ht => diagonal_bound h ht j)

lemma multiplier_bound (p : Model) (h : Generator T K G) (j : ℕ) :
    multiplier p G j T ≤ growth K*Real.exp (-μ p j*T) := by
  obtain ⟨hi,hv⟩ := half_weight h.time.1.le (show T ≤ T from le_rfl)
  have hb : ‖∫ t in (0:ℝ)..T, diagonal G j t‖ ≤
      ∫ t in (0:ℝ)..T, K*(Real.sqrt (T-t))⁻¹ := by
    refine intervalIntegral.norm_integral_le_of_norm_le h.time.1.le ?_ (hi.const_mul K)
    filter_upwards [Measure.ae_ne volume T] with t hne ht
    exact diagonal_bound h ⟨ht.1.le,ht.2.lt_of_ne hne⟩ j
  rw [intervalIntegral.integral_const_mul,hv,sub_zero,sub_self,Real.sqrt_zero,sub_zero,
    Real.norm_eq_abs] at hb
  rw [multiplier,growth,← Real.exp_add,Real.exp_le_exp]
  have hk := h.cost
  linarith only [(le_abs_self _).trans hb,
    mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr h.time.2) hk]

end FoldExit.Homogeneous
