module

public import Solution.FiniteValue.StarComparison

public section

/-! # Recovering spatial smoothness by a separate cutoff for each Fourier mode -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.FiniteValue
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
variable {d₀ : RangeData h}

lemma fourth_weight (hx : 0 < t) (hy : t ≤ 1) : t*logWeight (t^4) ≤ 4 := by
  have h₁ := sqrt_log_bound (sq_pos_of_pos hx) (pow_le_one₀ hx.le hy)
  rw [Real.sqrt_sq hx.le,Real.log_pow,abs_mul,abs_of_pos (by positivity : 0 < ((2:ℕ):ℝ))] at h₁
  rw [logWeight,Real.log_pow,abs_mul,abs_of_pos (by positivity : 0 < ((4:ℕ):ℝ))]
  push_cast at h₁ ⊢
  linarith only [h₁,hx]

lemma cutoff_error (ht : 1 ≤ t) (hc : c ∈ Ioc 0 1) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    A*logWeight ((c/t)^4)/t^2 + C*Real.sqrt ((c/t)^4)*logWeight ((c/t)^4) ≤
      ((A+C)*4/c)/t := by
  have hp := one_pos.trans_le ht
  have hh := hc.1
  have h₁ := fourth_weight (div_pos hh hp) ((div_le_one hp).mpr (hc.2.trans ht))
  have h₂ : Real.sqrt ((c/t)^4) ≤ 1/t^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sqrt_sq (sq_nonneg _),div_pow]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hh.le hc.2) (sq_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hC)
    (logWeight_pos ((c/t)^4)).le
  refine (add_le_add le_rfl h₃).trans ?_
  calc
    _ = (A+C)/(c*t)*(c/t*logWeight ((c/t)^4)) := by field_simp
    _ ≤ (A+C)/(c*t)*4 := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by ring

lemma cutoff_coordinate (hc : c ∈ Ioc 0 1) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hb : ∀ r ∈ Ioc 0 c, ∃ y, Sob p (l*2*2) y (A*logWeight r) ∧
      ‖y-w‖ ≤ C*Real.sqrt r*logWeight r) (j : ℕ) :
    |w j| ≤ ((A+C)*4/c)/q p j^l := by
  have ht : 1 ≤ q p j^l := one_le_pow₀ (q_ge_one p j)
  have hp := one_pos.trans_le ht
  have hy := div_pos hc.1 hp
  have hu := div_le_self hc.1.le ht
  obtain ⟨y,h₁,h₂⟩ := hb ((c/q p j^l)^4)
    ⟨pow_pos hy _,(pow_le_of_le_one hy.le (hu.trans hc.2) (by decide : (4:ℕ) ≠ 0)).trans hu⟩
  have h₃ := coordinate_bound h₁ j
  rw [pow_mul,pow_mul,Real.sqrt_sq (sq_nonneg _)] at h₃
  have h₄ : |w j-y j| ≤ ‖y-w‖ := by
    rw [norm_sub_rev]
    exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (w-y) j
  have h₅ : |w j| ≤ |y j| + |w j-y j| := by
    simpa only [add_sub_cancel] using abs_add_le (y j) (w j-y j)
  exact h₅.trans ((add_le_add h₃ (h₄.trans h₂)).trans
    (cutoff_error ht hc hA hC))

end FoldExit.FiniteValue
