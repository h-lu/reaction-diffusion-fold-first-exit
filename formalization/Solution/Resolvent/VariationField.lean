module

public import Solution.Resolvent.SelectedData

@[expose] public section

/-! # A family of weighted variations on the admissible translated paths -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Resolvent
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

open Classical in
def weighted (H : Patch h) (q : Selection h f) (s : Moment h a) (k : ℕ) :=
  if Ready H a s.trial then s.radius • q.path s.trial k s.time else 0

lemma weighted_eq (q : Selection h f) (s : Moment h a) (r : Ready H a s.trial) (k : ℕ) :
    weighted H q s k = s.radius • q.path s.trial k s.time := ite_eq_left r

lemma weighted_projected (q : Selection h f) : projected (a := a) (weighted H q) := by
  intro s k hk
  dsimp only [weighted]
  split
  · rename_i r
    rw [← projCLM_eq_proj,map_smul,projCLM_eq_proj]
    exact congrArg (s.radius • ·) ((r.segment q hk).projected s.valid)
  rw [← projCLM_eq_proj,map_zero]

lemma weighted_regular (ha : Slice H a) (q : Selection h f) :
    regular (a := a) (weighted H q) := by
  intro j
  obtain ⟨A,hA,hb⟩ := segment_growth ha j
  refine ⟨A*2,by positivity,?_⟩
  intro s k hk
  unfold weighted
  split
  · rename_i r
    have ht := sob_smul (hb (r.segment q hk) _ s.valid) s.radius
    rw [abs_of_pos s.radius_pos,mul_left_comm] at ht
    exact ht.mono (mul_le_mul_of_nonneg_left (sqrt_log_bound s.interval.1 s.interval.2) hA.le)
  exact ⟨by positivity,fun N => by simpa [weights] using sq_nonneg (A*2)⟩

def allowance (H : Patch h) (q : Selection h f) (s : Moment h a) :=
  s.precision + ‖weighted H q s s.rank-weighted H q s 0‖

lemma allowance_alignment (ha : Slice H a) (q : Selection h f) :
    Aligned H a (allowance H q) := by
  have hh (s : Moment h a) : s.precision ≤ allowance H q s :=
    le_add_of_nonneg_right (norm_nonneg _)
  exact ⟨ha,hh,compared.weaken (Y := Moment.coord) (aligned ha).coord hh⟩

lemma weighted_close (ha : Slice H a) (q : Selection h f) :
    Close (a := a) (allowance H q) (weighted H q) := by
  refine (weighted_regular ha q).both one_pos ?_
  intro s
  rw [one_mul]
  exact le_add_of_nonneg_left (fine_pos _ _).le

lemma drift_close (ha : Slice H a) (q : Selection h f) :
    Close (a := a) (allowance H q) (fun s k =>
      s.radius • slowD ip k (s.slow k) (weighted H q s k)) :=
  (weighted_close ha q).drift (allowance_alignment ha q) (weighted_projected q)

end FoldExit.Resolvent
