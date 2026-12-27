module

public import Solution.Remaining.ActualSystem

@[expose] public section

/-! # Absolute comparison of the branch and relative comparison of its slope -/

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
variable {err : Moment h a → ℝ}

theorem aligned (ha : Slice H a) : Aligned H a Moment.precision := by
  obtain ⟨L,hL,hb⟩ := slope_system ha
  refine ⟨ha,fun _ => le_rfl,pair_of ip.hR_inc_pos ?_ (meanCost_pos hL) ?_⟩
  · intro s
    simp only [Real.norm_eq_abs]
    exact ⟨(s.root s.left).mean.le,(s.root s.right).mean.le⟩
  intro s
  rw [Real.norm_eq_abs]
  exact (hb s.trial).mean_bound s.closed

theorem relative (ha : Slice H a) :
    ∃ M > (0:ℝ), ∀ s : Moment h a, |s.slope s.rank-s.slope 0| ≤
      M*s.precision*Real.sqrt s.margin := by
  obtain ⟨L,hL,hb⟩ := slope_system ha
  have hp := slopeFloor_pos
  have hm := meanCost_pos hL
  refine ⟨(L*(1+meanCost L))/slopeFloor,by positivity,?_⟩
  intro s
  have hh := (hb s.trial).squared_bound s.closed
  exact (slope_relative hp s.interval.1 (s.lower s.left) (s.lower s.right) hh).trans_eq (by
    change _ = L*(1+meanCost L)/slopeFloor*s.trial.precision*Real.sqrt s.margin
    ring)

abbrev Moment.radius (s : Moment h a) := Real.sqrt s.margin
abbrev Moment.ratio (s : Moment h a) (k : ℕ) := s.radius/s.slope k

lemma Moment.radius_pos (s : Moment h a) : 0 < s.radius := Real.sqrt_pos.mpr s.interval.1
lemma Moment.radius_le (s : Moment h a) : s.radius ≤ 1 := Real.sqrt_le_one.mpr s.interval.2

lemma Moment.ratio_bound (s : Moment h a) (hk : s.active k) :
    ‖s.ratio k‖ ≤ 1/slopeFloor := by
  have hs := slope_negative (s.root hk)
  change s.slope k < 0 at hs
  have hp := slopeFloor_pos
  rw [ratio,Real.norm_eq_abs,abs_div,abs_of_pos s.radius_pos,abs_of_neg hs]
  rw [div_le_div_iff₀ (neg_pos.mpr hs) hp,one_mul,mul_comm]
  exact s.lower hk

lemma inverse_difference {x y : ℝ} (hp : 0 < α) (hr : 0 < r)
    (hx : α*r ≤ -x) (hy : α*r ≤ -y) (hd : |x-y| ≤ C*r) :
    |r/x-r/y| ≤ C/α^2 := by
  have h₁ := neg_pos.mp ((mul_pos hp hr).trans_le hx)
  have h₂ := neg_pos.mp ((mul_pos hp hr).trans_le hy)
  rw [show r/x-r/y = r*(y-x)/(x*y) by field_simp [h₁.ne,h₂.ne],abs_div,
    abs_mul,abs_mul,abs_of_pos hr,abs_of_neg h₁,abs_of_neg h₂,abs_sub_comm y x]
  have hm := mul_le_mul_of_nonneg_left hd hr.le
  refine (div_le_div₀ ((mul_nonneg hr.le (abs_nonneg _)).trans hm) hm
    (by positivity) (mul_le_mul hx hy (mul_pos hp hr).le (neg_pos.mpr h₁).le)).trans_eq ?_
  field_simp

theorem ratio_pair (ha : Slice H a) :
    paired Moment.precision (fun s : Moment h a => s.ratio s.rank) (fun s => s.ratio 0) := by
  obtain ⟨C,hC,hb⟩ := relative ha
  have hp := slopeFloor_pos
  refine pair_of (one_div_pos.mpr hp) (fun s =>
    ⟨s.ratio_bound s.left,s.ratio_bound s.right⟩) (div_pos hC (pow_pos hp 2)) ?_
  intro s
  rw [Real.norm_eq_abs]
  exact (inverse_difference hp s.radius_pos (s.lower s.left) (s.lower s.right) (hb s)).trans_eq
    (by ring)

end FoldExit.Remaining
