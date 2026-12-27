module

public import Solution.Remaining.ThirdOrderDirection

@[expose] public section

/-! # Transfer of the coefficients in the squared-slope differential equation -/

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

abbrev Moment.rate (s : Moment h a) (k : ℕ) := fieldRate ip k (s.slow k) (s.velocity k)
abbrev Moment.mixed (s : Moment h a) (k : ℕ) := mixedRate ip k (s.slow k) (s.velocity k)
abbrev Moment.curve (s : Moment h a) (k : ℕ) := curvature ip k (s.slow k)
abbrev Moment.turn (s : Moment h a) (k : ℕ) := squareFlow ip k (s.slow k) (s.velocity k)
abbrev Moment.speed (s : Moment h a) (k : ℕ) := meanFlow ip k (s.slow k) (s.velocity k)

lemma Aligned.rate (q : Aligned H a err) :
    paired err (fun s => s.rate s.rank) (fun s => s.rate 0) :=
  q.inputs.along q.power (extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp)
    (extended_comparison ip.rp.fc.fb.hL ip.rp.fc.fb.gp) q.velocity (full_velocity q.start)

lemma Aligned.mixed (q : Aligned H a err) :
    paired err (fun s => s.mixed s.rank) (fun s => s.mixed 0) := by
  have hd := extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  have hp := extended_comparison ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  exact along_third q.inputs q.power hd.vary_step (hp.vary_step hd (by decide))
    q.velocity (full_velocity q.start)

lemma Aligned.slope (q : Aligned H a err) :
    paired err (fun s => s.slope s.rank) (fun s => s.slope 0) := by
  have hd := extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  have hp := extended_comparison ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  exact q.inputs.value q.power (by decide : 0 < 3) hd.vary_step
    (variation_bound hd) (precise_three hp hd).1

lemma Aligned.curve (q : Aligned H a err) :
    paired err (fun s => s.curve s.rank) (fun s => s.curve 0) := by
  have hd := extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  have hp := extended_comparison ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  exact q.inputs.value q.power (by decide : 0 < 2) hd.vary_step.vary_step
    (variation_bound hd.vary_step) (precise_three hp hd).2.1

lemma Aligned.turn (q : Aligned H a err) :
    paired err (fun s => s.turn s.rank) (fun s => s.turn 0) :=
  (paired.constant q.coord.nn (2:ℝ)).mul ((q.slope.mul q.mixed).sub (q.rate.mul q.curve))

lemma Aligned.speed (q : Aligned H a err) :
    ∃ L > (0:ℝ), ∀ s : Moment h a, |s.speed s.rank-s.speed 0| * Real.sqrt s.margin ≤
      L*(err s + |s.slope s.rank^2-s.slope 0^2|/s.margin) := by
  obtain ⟨C,hC,hb⟩ := q.rate
  exact ⟨_,quotientCost_pos hC,fun s => flow_bound s.interval.1 (s.lower s.left)
    (s.lower s.right) hC (q.positive s).le (hb s).2.2 (hb s).2.1⟩

end FoldExit.Remaining
