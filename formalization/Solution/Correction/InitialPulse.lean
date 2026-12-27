module

public import Solution.Correction.MemoryGap

@[expose] public section

/-! # Unresolved heat modes at two derivatives above the weak norm -/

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

def pulse (p : Model) (n : ℕ) (t : ℝ) := Real.exp (-μ p n*t)*q p n

lemma pulse_pos (p : Model) (n : ℕ) (t : ℝ) : 0 < pulse p n t :=
  mul_pos (Real.exp_pos _) (q_pos _ _)

lemma pulse_cont (p : Model) (n : ℕ) : Continuous (pulse p n) := by unfold pulse; fun_prop

lemma pulse_integral (hn : Leakage.Large p n) (t : ℝ) :
    ∫ s in (0:ℝ)..t, pulse p n s ≤ 2 := by
  unfold pulse
  rw [intervalIntegral.integral_mul_const]
  have hq := q_pos p n
  refine (mul_le_mul_of_nonneg_right ((int_exp_neg_le (one_pos.trans_le hn.full)).trans hn.inv)
    hq.le).trans_eq ?_
  unfold Leakage.gap
  field_simp

lemma lower_tail (hh : 1 ≤ p.h) (hu : Sob p (order p) (high n u) A) :
    ‖lower p (order p) (high n u)‖ ≤ q p n*scale p n*A := by
  have hp := q_pos p n
  have he : q p n*scale p n = 1/q p n^(order p) := by
    have hh' : order p+1 = p.h := by unfold order; omega
    unfold scale
    rw [← hh',pow_succ]
    field_simp
  rw [he]
  apply high_to_low hu (by positivity)
  intro j
  have hq := q_pos p j
  rw [lower_apply,div_pow,Real.sq_sqrt (by positivity),high_mode]
  split
  · simp
  have hn : n ≤ j := by omega
  rw [div_pow,one_pow,one_div,← div_eq_inv_mul,div_le_div_iff₀ (by positivity) (by positivity),
    mul_right_comm (q p j ^ _),← pow_add,mul_comm (q p j ^ _),← pow_mul,← two_mul,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (q_mono _ hn) _) (sq_nonneg _)

lemma heat_pulse (hh : 1 ≤ p.h) (hn : Leakage.Large p n) (hc : 0 ≤ C)
    (hu : Sob p (order p) (high n u) (Real.exp (-μ p n*t)*A+C/μ p n)) :
    ‖lower p (order p) (high n u)‖ ≤ scale p n*(pulse p n t*A+2*C) := by
  refine (lower_tail hh hu).trans ?_
  have hi : 1/μ p n*q p n ≤ 2 := by
    refine (mul_le_mul_of_nonneg_right hn.inv (q_pos p n).le).trans_eq ?_
    rw [Leakage.gap,mul_assoc,inv_mul_cancel₀ (q_pos _ _).ne',mul_one]
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (scale_pos p n).le) hc
  unfold pulse
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

end FoldExit.Correction
