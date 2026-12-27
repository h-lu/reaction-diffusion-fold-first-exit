module

public import Solution.Correction.ZoneInverse

@[expose] public section

/-! # Simultaneous regularity and difference bounds at two ranks -/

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

structure PairEstimate (p : Model) (j : ℕ) (ε : ℝ) (u u' : X) (A : ℝ) : Prop where
  left : Sob p (order p) u A
  right : Sob p (order p) u' A
  gap : ‖lower p j (u'-u)‖ ≤ A*ε

abbrev Smooth (p : Model) := PairEstimate p (order p)
abbrev Weak (p : Model) := PairEstimate p (order p+2)
abbrev Rough (p : Model) (ε : ℝ) (w w' : X) :=
  Smooth p ε (lower p 2 w) (lower p 2 w')

lemma PairEstimate.mono (hu : PairEstimate p j ε u u' A) (he : 0 ≤ ε)
    (ha : A ≤ C) : PairEstimate p j ε u u' C :=
  ⟨hu.left.mono ha,hu.right.mono ha,hu.gap.trans (mul_le_mul_of_nonneg_right ha he)⟩

lemma PairEstimate.enlarge (hu : PairEstimate p j ε u u' A) (he : ε ≤ a) :
    PairEstimate p j a u u' A :=
  ⟨hu.left,hu.right,hu.gap.trans (mul_le_mul_of_nonneg_left he hu.left.nn)⟩

lemma PairEstimate.lower (hu : PairEstimate p j ε u u' A) (hj : j ≤ k) :
    PairEstimate p k ε u u' A :=
  ⟨hu.left,hu.right,(lower_antitone p hj _).trans hu.gap⟩

lemma PairEstimate.add (hu : PairEstimate p j ε u u' A) (hv : PairEstimate p j ε v v' C) :
    PairEstimate p j ε (u+v) (u'+v') (A+C) := by
  refine ⟨sob_add hu.left hv.left,sob_add hu.right hv.right,?_⟩
  rw [add_sub_add_comm,map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add hu.gap hv.gap)

lemma PairEstimate.sub (hu : PairEstimate p j ε u u' A) (hv : PairEstimate p j ε v v' C) :
    PairEstimate p j ε (u-v) (u'-v') (A+C) := by
  refine ⟨sob_sub hu.left hv.left,sob_sub hu.right hv.right,?_⟩
  rw [sub_sub_sub_comm,map_sub,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hu.gap hv.gap)

lemma asRough (hu : Weak p ε u u' A) : Rough p ε u u' A := by
  refine ⟨shifted_of hu.left,shifted_of hu.right,?_⟩
  rw [← map_sub,← lower_add]
  exact hu.gap

lemma rough_gap (hu : Rough p ε u u' A) : weak p (order p) (u'-u) ≤ A*ε := by
  rw [weak,lower_add,map_sub]
  exact hu.gap

lemma project_gap (hh : 1 ≤ p.h) (he : scale p n ≤ ε) (hu : Weak p ε u u' A) :
    Weak p ε (proj n (Q u)) (proj 0 (Q u')) (A+A) := by
  have ha := hu.left.nn
  have hab := le_add_of_nonneg_right (a := A) ha
  refine ⟨(sob_proj (sob_Q hu.left) n).mono hab,(sob_proj (sob_Q hu.right) 0).mono hab,?_⟩
  rw [proj_zero,show Q u' - proj n (Q u) = high n (Q u') + proj n (Q (u'-u)) by
    rw [high,← QCLM_eq_Q (_-_),map_sub,QCLM_eq_Q,QCLM_eq_Q,
      ← projCLM_eq_proj n (_-_),map_sub,projCLM_eq_proj,projCLM_eq_proj]; abel,add_mul]
  refine (weak_add _ _ _ _).trans (add_le_add ?_
    ((weak_proj _ _ _ _).trans ((weak_Q _ _ _).trans hu.gap)))
  exact (tail_weak hh (sob_Q hu.right) n).trans
    ((mul_le_mul_of_nonneg_right he ha).trans_eq (mul_comm _ _))

end FoldExit.Correction
