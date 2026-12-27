module

public import Solution.Remaining.PathInputs

public section

/-! # Comparing the force and velocity with the extra coordinate error -/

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

lemma Aligned.fields (q : Aligned H a err) :
    ∃ A ≥ (1:ℝ), ∀ s : Moment h a,
      Fields p 0 (s.fast 0-s.fast s.rank) (s.slow 0-s.slow s.rank) (A*err s) := by
  obtain ⟨C,hC,hb⟩ := q.fast
  obtain ⟨K,hK,hv⟩ := q.slow
  refine ⟨max 1 (max C K),le_max_left _ _,?_⟩
  intro s
  have hp := (q.positive s).le
  refine ⟨sob_zero.mpr ?_,sob_zero.mpr ?_⟩
  · rw [norm_sub_rev]
    exact (hb s).2.2.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hp)
  rw [norm_sub_rev]
  exact (hv s).2.2.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) hp)

lemma Aligned.forcing (q : Aligned H a err) :
    paired err (fun s => s.force s.rank) (fun s => s.force 0) := by
  obtain ⟨A,hA,hr⟩ := moment_fields q.start (0+2*(p.h+1))
  obtain ⟨M,hM,hm⟩ := moment_force q.start 0
  obtain ⟨C,hC,hv⟩ := q.fields
  obtain ⟨L,hL,hb⟩ := source_change h.W.region hA.le 0 (p.h+1)
  refine pair_of hM (fun s => ⟨(hm s s.left).norm,(hm s s.right).norm⟩)
    (mul_pos hL (one_pos.trans_le hC)) ?_
  intro s
  rw [norm_sub_rev,mul_assoc]
  have he := (q.floor s).trans (le_mul_of_one_le_left (q.positive s).le hC)
  exact (hb (moment_range s s.right) (moment_range s s.left)
    (hr s s.right) (hr s s.left) he (hv s)).slow.norm

lemma Aligned.velocity (q : Aligned H a err) :
    paired err (fun s => s.velocity s.rank) (fun s => s.velocity 0) := by
  obtain ⟨A,hA,hr⟩ := moment_velocity q.start 0
  obtain ⟨L,hL,hb⟩ := q.forcing
  obtain ⟨C,hC,hv⟩ := path_gap q.start (0+2)
  refine pair_of hA (fun s => ⟨(hr s s.left).norm,(hr s s.right).norm⟩) (add_pos hC hL) ?_
  intro s
  have ht := (lap_estimate (hv s.trial s.time s.closed)
    (lap_subtract (s.motion s.right).2.1 (s.motion s.left).2.1)).norm
  have hc : C*s.trial.precision ≤ C*err s := mul_le_mul_of_nonneg_left (q.floor s) hC.le
  rw [norm_sub_rev,show s.velocity 0-s.velocity s.rank =
    (s.velocity 0-s.force 0-(s.velocity s.rank-s.force s.rank)) -
      (s.force s.rank-s.force 0) by abel,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ht.trans hc) (hb s).2.2)

lemma full_velocity (ha : Slice H a) :
    regularFamily p (fun s : Moment h a => s.velocity 0) := by
  apply regular_of
  intro j
  obtain ⟨A,hA,hb⟩ := moment_velocity ha j
  exact ⟨A,hA,fun s => hb s s.right⟩

end FoldExit.Remaining
