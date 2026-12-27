module

public import Solution.Analytic.HeatPoint

@[expose] public section

/-! # Uniform exponential damping after half the entrance time -/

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

def heatRadius (p : Model) (b : ℝ) := μ p 1 * (b/4)
def heatCost (b : ℝ) := (b/4)⁻¹

lemma radius_pos (hL : 0 < p.L) (hb : 0 < b) : 0 < heatRadius p b :=
  mul_pos (mu_pos hL one_pos) (by positivity)

lemma cost_pos (hb : 0 < b) : 0 < heatCost b := by unfold heatCost; positivity

lemma mode_linear (p : Model) (j : ℕ) : μ p 1 * (j:ℝ) ≤ μ p j := by
  have hh : μ p j = μ p 1 * (j:ℝ)^2 := by simp only [μ,Nat.cast_one]; ring
  rw [hh]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) j))
    (mu_nonneg p 1)

lemma heat_damp (hb : 0 < b) (ht : b/2 ≤ T) (p : Model) (t : ℝ) (j : ℕ) :
    weight (heatRadius p b) t j * Real.exp (-μ p j * T) ≤ Real.exp (-μ p j * (b/4)) := by
  rw [weight,← Real.exp_add,Real.exp_le_exp]
  have hu : heatRadius p b*j ≤ μ p j*(b/4) := by
    rw [heatRadius,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mode_linear p j) (by positivity)
  linarith only [(min_le_left _ t).trans hu,mul_le_mul_of_nonneg_left ht (mu_nonneg p j)]

lemma single_heat (hb : 0 < b) (a : ℝ) :
    a * Real.exp (-a*(b/4)) ≤ heatCost b := by
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    heatCost,← div_eq_inv_mul,le_div_iff₀ (by positivity : 0 < b/4)]
  linarith only [Real.add_one_le_exp (a*(b/4))]

lemma double_heat (hb : 0 < b) (ht : b/2 ≤ T) (ha : 0 ≤ a) :
    a^2 * Real.exp (-a*T) ≤ heatCost b ^ 2 := by
  have he : Real.exp (-a*T) ≤ Real.exp (-a*(b/4)) ^ 2 := by
    rw [sq,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left ht ha]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ha (Real.exp_pos _).le) (single_heat hb a) _

lemma coord_estimate (hc : 0 ≤ C) (h : ∀ j, |u j| ≤ C*|w j|) : ‖u‖ ≤ C*‖w‖ := by
  rw [← abs_of_nonneg hc,← Real.norm_eq_abs,← norm_smul]
  apply compare_norm
  intro j
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hc]
  exact h j

end FoldExit.Analytic
