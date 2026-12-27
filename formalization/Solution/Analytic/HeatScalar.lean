module

public import Solution.Analytic.HeatStrip

public section

/-! # Two scalar remainders for the heat multiplier -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}

lemma exp_support (a t s : ℝ) :
    -a*(t-s)*Real.exp (-a*s) ≤ Real.exp (-a*t)-Real.exp (-a*s) := by
  have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a*(t-s))) (Real.exp_pos (-a*s)).le
  rw [← Real.exp_add,show -a*(t-s)+ -a*s = -a*t by ring] at hu
  linarith only [hu]

lemma scalar_speed (hb : 0 < b) (ht : b/2 ≤ t) (hs : b/2 ≤ s) (ha : 0 ≤ a) :
    a*|Real.exp (-a*t)-Real.exp (-a*s)| ≤ heatCost b ^ 2*|t-s| := by
  rw [← abs_of_nonneg ha,← abs_mul,abs_of_nonneg ha]
  refine abs_le.mpr ⟨?_,?_⟩
  · have hu := mul_le_mul_of_nonneg_left (exp_support a t s) ha
    have hv := mul_le_mul_of_nonneg_left (le_abs_self (t-s))
      (mul_nonneg (sq_nonneg a) (Real.exp_pos (-a*s)).le)
    linarith only [hu,hv,mul_le_mul_of_nonneg_right (double_heat hb hs ha) (abs_nonneg (t-s))]
  have hu := mul_le_mul_of_nonneg_left (exp_support a s t) ha
  have hv := mul_le_mul_of_nonneg_left (neg_le_abs (t-s))
    (mul_nonneg (sq_nonneg a) (Real.exp_pos (-a*t)).le)
  linarith only [hu,hv,mul_le_mul_of_nonneg_right (double_heat hb ht ha) (abs_nonneg (t-s))]

lemma scalar_field (hb : 0 < b) (ht : b/2 ≤ t) (hs : b/2 ≤ s) (ha : 0 ≤ a) :
    |Real.exp (-a*t)-Real.exp (-a*s) - (t-s)*(-a*Real.exp (-a*s))| ≤ heatCost b ^ 2*(t-s)^2 := by
  rw [abs_of_nonneg (by linarith only [exp_support a t s] :
    0 ≤ Real.exp (-a*t)-Real.exp (-a*s) - (t-s)*(-a*Real.exp (-a*s)))]
  have hu := le_abs_self (-a*(Real.exp (-a*t)-Real.exp (-a*s))*(t-s))
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg ha] at hu
  have hv := mul_le_mul_of_nonneg_right (scalar_speed hb ht hs ha) (abs_nonneg (t-s))
  rw [mul_assoc _ |t-s|,← sq, sq_abs] at hv
  linarith only [exp_support a s t,hu,hv]

end FoldExit.Analytic
