module

public import Solution.Remaining.SquaredSpeed

@[expose] public section

/-! # Comparison of the singular scalar quotients by their squared denominators -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Remaining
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
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}

lemma quotient_bound {x y : ℝ} (hp : 0 < α) (hr : 0 < r)
    (hu : α*Real.sqrt r ≤ -d₁) (hv : α*Real.sqrt r ≤ -d₂)
    (hc : 0 ≤ C) (hx : |x-y| ≤ C*δ) (hy : |y| ≤ C) :
    |(-x)/d₁-(-y)/d₂| * Real.sqrt r ≤
      C/α * δ + C/α^3 * (|d₁^2-d₂^2| / r) := by
  have hs := Real.sqrt_pos.mpr hr
  have h₁ : d₁ < 0 := neg_pos.mp ((mul_pos hp hs).trans_le hu)
  have h₂ : d₂ < 0 := neg_pos.mp ((mul_pos hp hs).trans_le hv)
  let q := |d₁^2-d₂^2|/r
  have hq : 0 ≤ q := div_nonneg (abs_nonneg _) hr.le
  have ht := slope_relative hp hr hu hv (show |d₁^2-d₂^2| ≤ q*r by
    unfold q; rw [div_mul_cancel₀ _ hr.ne'])
  have he : (-x)/d₁-(-y)/d₂ = -(x-y)/d₁ + y*(d₁-d₂)/(d₁*d₂) := by
    field_simp [h₁.ne,h₂.ne]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hs.le).trans ?_
  rw [add_mul,abs_div,abs_neg,abs_div,abs_mul,abs_mul,abs_of_neg h₁,abs_of_neg h₂]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_right (div_le_div₀ ((abs_nonneg _).trans hx) hx
      (mul_pos hp hs) hu) hs.le).trans_eq (by field_simp)
  have hden := mul_le_mul hu hv (mul_pos hp hs).le (neg_pos.mpr h₁).le
  have hnum := mul_le_mul hy ht (abs_nonneg _) hc
  refine (mul_le_mul_of_nonneg_right (div_le_div₀ ((mul_nonneg (abs_nonneg _)
    (abs_nonneg _)).trans hnum) hnum (by positivity) hden) hs.le).trans_eq ?_
  change C*(q/α*Real.sqrt r)/(α*Real.sqrt r*(α*Real.sqrt r))*Real.sqrt r = C/α^3*q
  field_simp

def quotientCost (C : ℝ) := C/slopeFloor+C/slopeFloor^3

lemma quotientCost_pos (hc : 0 < C) : 0 < quotientCost C := by
  have := slopeFloor_pos
  unfold quotientCost
  positivity

lemma flow_bound (hr : 0 < r) (hu : slopeFloor*Real.sqrt r ≤ -slope ip n v)
    (hv : slopeFloor*Real.sqrt r ≤ -slope ip 0 v') (hc : 0 < C) (he : 0 ≤ δ)
    (hx : ‖fieldRate ip n v w-fieldRate ip 0 v' w'‖ ≤ C*δ) (hy : ‖fieldRate ip 0 v' w'‖ ≤ C) :
    |meanFlow ip n v w - meanFlow ip 0 v' w'| * Real.sqrt r ≤
      quotientCost C*(δ + |slope ip n v^2-slope ip 0 v'^2|/r) := by
  rw [Real.norm_eq_abs] at hx hy
  refine (quotient_bound slopeFloor_pos hr hu hv hc.le hx hy).trans ?_
  have := slopeFloor_pos
  unfold quotientCost
  rw [add_mul,mul_add,mul_add]
  linarith only [show 0 ≤ C/slopeFloor*(|slope ip n v^2-slope ip 0 v'^2|/r) by positivity,
    show 0 ≤ C/slopeFloor^3*δ by positivity]

end FoldExit.Remaining
