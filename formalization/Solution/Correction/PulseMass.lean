module

public import Solution.Correction.InitialPulse

public section

/-! # Gronwall after removing the rapidly damped initial contribution -/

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

lemma subtract_pulse (hn : Leakage.Large p n) (hT : T ∈ Icc (0:ℝ) 1) (hL : 0 < L)
    (hA : 0 ≤ A) (hC : 0 ≤ C) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hb : ∀ t ∈ Icc 0 T, f t ≤ pulse p n t*A+C+L*∫ s in (0:ℝ)..t, f s) :
    ∀ t ∈ Icc 0 T, f t ≤ pulse p n t*A+Real.exp L*(C+L*(2*A)) := by
  let g := fun s => pulse p n s*A
  have hg : Continuous g := (pulse_cont _ _).mul continuous_const
  have hi := gronwall_forcing_exp (u := fun t => f t-g t) (g := fun _ => (0:ℝ))
    (A := C+L*(2*A)) hT.1 hL (hf.sub hg.continuousOn) continuousOn_const
  have hu (t : ℝ) (_ht : t ∈ Icc 0 T) : (∫ s in (0:ℝ)..t, g s) ≤ 2*A := by
    unfold g
    rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right (pulse_integral hn _) hA
  specialize hi (fun t ht => ?_)
  · rw [intervalIntegral.integral_sub
      ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (hg.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_zero,add_zero]
    change f t-pulse p n t*A ≤ _
    linarith only [hb t ht,mul_le_mul_of_nonneg_left (hu t ht) hL.le]
  intro t ht
  have hr := hi t ht
  simp only [sub_zero,mul_zero,intervalIntegral.integral_zero,add_zero,g] at hr
  have he := Real.exp_le_exp.mpr (mul_le_of_le_one_right hL.le (ht.2.trans hT.2))
  linarith only [hr,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ C+L*(2*A))]

lemma integrate_pulse (hn : Leakage.Large p n) (ht : t ∈ Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 t))
    (hb : ∀ s ∈ Icc 0 t, f s ≤ ε*(pulse p n s*A+C)) :
    ∫ s in (0:ℝ)..t, f s ≤ ε*(2*A+C) := by
  have hp : Continuous (fun s => pulse p n s*A) := (pulse_cont p n).mul (continuous_const (y := A))
  have hh : Continuous (fun s => ε*(pulse p n s*A+C)) := (hp.add (continuous_const (y := C))).const_mul ε
  have hi := intervalIntegral.integral_mono_on (μ := volume) ht.1 (hf.intervalIntegrable_of_Icc ht.1)
    (hh.intervalIntegrable 0 t) hb
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (hp.intervalIntegrable _ _) intervalIntegrable_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (pulse_integral hn _) hA) (mul_le_of_le_one_left hC ht.2)) hε)

end FoldExit.Correction
