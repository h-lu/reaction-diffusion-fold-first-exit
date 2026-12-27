module

public import Solution.Transport.ProfileBarrier

public section

/-! # Propagation of strict pointwise bounds and the history estimate -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Transport
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Paths h l e σ}
variable {α β : ℝ → ℝ} {Z : ℝ} {c : Control h l H}

lemma Barrier.restrict (q : Barrier c C P s t α β) (hx : T ∈ Icc s t) :
    Barrier c C P s T α β := by
  have hi := Icc_subset_Icc (le_refl s) hx.2
  exact ⟨q.left,hx.1,hx.2.trans q.right,q.prev,q.start,q.inc.mono hi,
    fun y hy => q.size y (hi hy),fun y hy => q.slow y (hi hy),fun y hy => q.mean y (hi hy)⟩

lemma Barrier.terminal (q : Barrier c C P s t α β) (j : VelocityBounds ip.rp.fc C)
    (g : Ready P H) :
    |da P t| < α t ∧ ‖dv P t‖ < β t ∧ ‖du P t‖ < c.width*α t := by
  have hi := Icc_subset_Icc q.left q.right
  obtain ⟨hu,hv,ha⟩ := continuous_coord P
  have hα : ContinuousOn α (Icc s t) :=
    fun x hx => (q.mean x hx).choose_spec.1.continuousAt.continuousWithinAt
  have hβ : ContinuousOn β (Icc s t) :=
    fun x hx => (q.slow x hx).choose_spec.1.continuousAt.continuousWithinAt
  have hh := three_levels q.order ((ha.mono hi).abs.sub hα) ((hv.mono hi).norm.sub hβ)
    ((hu.mono hi).norm.sub (continuousOn_const.mul hα : ContinuousOn
      (fun x => c.width*α x) (Icc s t)))
  simp only [Pi.sub_apply,sub_neg,sub_nonpos] at hh
  exact hh q.start (fun _ hx => q.improve j g hx)

lemma Barrier.past (q : Barrier c C P s t α β) (j : VelocityBounds ip.rp.fc C)
    (g : Ready P H) : history P t (c.width*α t) := by
  refine q.history_at (right_mem_Icc.mpr q.order) ?_
  intro y hy
  have hb := (q.restrict hy).terminal j g
  exact ⟨hb.2.1.le,hb.2.2.le⟩

end FoldExit.Transport
