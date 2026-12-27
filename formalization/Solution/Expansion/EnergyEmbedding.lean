module

public import Solution.Expansion.SecondError

@[expose] public section

/-! # Uniform pointwise control from a bounded phase norm and a small energy norm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Expansion
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.LocalFlow FoldExit.Tails FoldExit.Dual FoldExit.Leakage
open FoldExit.Span FoldExit.Shift FoldExit.Sensitivity FoldExit.Injection
open FoldExit.Deep FoldExit.Kick FoldExit.Kernel FoldExit.Convolution MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {W : Sensitivity.Domain ip B m} {r : Run}
  {u v w z u₀ v₀ : X} {U V f g : ℝ → X} {R S : ℝ → ℝ}
  {e l h₁ : ℕ → ℝ} {ys : ℕ → Input} {N : ℕ → ℕ} {fast : Bool}
  {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X}
  {P₁ P₂ : ℕ → ℝ → X →L[ℝ] X}
variable {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}
variable {hl : 0 < p.L}
open FoldExit.Coupling FoldExit.FirstVariation FoldExit.SmoothInput
variable {φ : Reaction} {lam : Option ℝ} {r₀ : ℝ} {ts : ℕ → ℝ}
variable {φ₀ : ℕ → ℕ}
open FoldExit.Background
variable {ψ : Reaction} {Z : X →L[ℝ] X}
open FoldExit.Principal
variable {z₀ : ℝ × ℝ} {u' v' ξ η : X}

def cap (p : Model) (c a : ℝ) (j : ℕ) := min |a| (c⁻¹ * (q p j)⁻¹)

lemma cap_sum (hl : 0 < p.L) (hc : 0 < c) (a : ℝ) : Summable (cap p c a) := by
  apply Summable.of_nonneg_of_le _ (fun _ => min_le_right _ _) ((summable_inv_q hl).mul_left c⁻¹)
  intro j
  exact le_min (abs_nonneg _) (mul_nonneg (inv_pos.mpr hc).le (inv_pos.mpr (q_pos p j)).le)

lemma coef_cap (hc : 0 < c) (hu : ‖lower p 1 u‖ ≤ a) (j : ℕ) :
    |coef p u j| ≤ c * (u j)^2 + cap p c a j := by
  have hb : |coef p u j| ≤ a := by
    rw [lower_one] at hu
    simpa only [Real.norm_eq_abs,coefficients_apply] using
      (lp.norm_apply_le_norm (by norm_num) (coefficients p u) j).trans hu
  rw [cap,add_min]
  refine le_min ((hb.trans (le_abs_self a)).trans (le_add_of_nonneg_left (by positivity))) ?_
  have hq := q_pos p j
  have hsq := sq_nonneg (c * |u j| - (Real.sqrt (q p j))⁻¹)
  have hi : ((Real.sqrt (q p j))⁻¹)^2 = (q p j)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt hq.le]
  rw [sub_sq,mul_pow,sq_abs,hi] at hsq
  rw [coef,abs_div,abs_of_pos (Real.sqrt_pos.mpr hq),div_eq_mul_inv]
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [mul_add,mul_inv_cancel_left₀ hc.ne']
  nlinarith only [hsq,show 0 ≤ c * (|u j| * (Real.sqrt (q p j))⁻¹) by positivity]

lemma sum_cap (hl : 0 < p.L) (hc : 0 < c) (hC : ‖u‖ ≤ C) (hu : ‖lower p 1 u‖ ≤ a)
    (x : ℝ) : |value p u x| ≤ Real.sqrt 2 * (c*C^2 + ∑' j, cap p c a j) := by
  have h₁ := ((summable_sq u).mul_left c).add (cap_sum hl hc a)
  have hb (j : ℕ) : ‖coef p u j * mode p j x‖ ≤ Real.sqrt 2 * (c*(u j)^2 + cap p c a j) := by
    rw [Real.norm_eq_abs,abs_mul,mul_comm]
    exact mul_le_mul (mode_abs_le p j x) (coef_cap hc hu j) (abs_nonneg _) (Real.sqrt_nonneg _)
  have h₂ := h₁.mul_left (Real.sqrt 2)
  have h₃ := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hb h₂
  refine (norm_tsum_le_tsum_norm h₃).trans ((h₃.tsum_le_tsum hb h₂).trans ?_)
  simp only [tsum_mul_left,((summable_sq u).mul_left c).tsum_add (cap_sum hl hc a),
    ← norm_sq_eq_tsum]
  gcongr

end FoldExit.Expansion
