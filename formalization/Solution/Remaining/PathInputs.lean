module

public import Solution.Remaining.Moment

@[expose] public section

/-! # Smooth graph inputs with a variable error bound -/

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

lemma moment_fields (ha : Slice H a) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ (s : Moment h a) {k}, s.active k → Fields p j (s.fast k) (s.slow k) A := by
  obtain ⟨A,hA,hb⟩ := regular_path ha j
  exact ⟨A,hA,fun s _ hk => hb s.trial _ _ (s.trial.in_range hk s.closed)⟩

lemma moment_force (ha : Slice H a) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ (s : Moment h a) {k}, s.active k → Sob p j (s.force k) A := by
  obtain ⟨A,hA,hb⟩ := force_regular ha j
  exact ⟨A,hA,fun s _ hk => hb s.trial _ _ (s.trial.in_range hk s.closed)⟩

lemma moment_velocity (ha : Slice H a) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ (s : Moment h a) {k}, s.active k → Sob p j (s.velocity k) A := by
  obtain ⟨A,hA,hb⟩ := moment_fields ha (j+2)
  obtain ⟨C,hC,hs⟩ := moment_force ha j
  refine ⟨A+C,by positivity,?_⟩
  intro s k hk
  have ht := lap_estimate (hb s hk).slow (s.motion hk).2.1
  simpa only [sub_add_cancel] using sob_add ht (hs s hk)

lemma moment_range (s : Moment h a) (hk : s.active k) :
    Range p h.R ip.R_inc 0 (s.fast k) (s.slow k) :=
  ⟨h.W.region.cover,by rw [abs_zero]; exact h.W.region.pos.le,(s.root hk).graph.le,(s.root hk).small.le⟩

structure Aligned (H : Patch h) (a : ℝ) (err : Moment h a → ℝ) : Prop where
  start : Slice H a
  floor : ∀ s, s.precision ≤ err s
  coord : paired err (fun s => s.coord s.rank) (fun s => s.coord 0)

lemma initial_path (ha : Slice H a) : Aligned H a budget := by
  refine ⟨ha,fun s => s.budget_ge,pair_of ip.hR_inc_pos ?_ one_pos ?_⟩
  · intro s
    simp only [Real.norm_eq_abs]
    exact ⟨(s.root s.left).mean.le,(s.root s.right).mean.le⟩
  intro s
  rw [Real.norm_eq_abs,one_mul]
  exact le_add_of_nonneg_left s.precision_pos.le

lemma Aligned.positive (q : Aligned H a err) (s : Moment h a) : 0 < err s :=
  s.precision_pos.trans_le (q.floor s)
lemma Aligned.power (q : Aligned H a err) :
    CoeffError.floor p Moment.rank err (p.h+1) := q.floor

lemma Aligned.slow (q : Aligned H a err) :
    paired err (fun s => s.slow s.rank) (fun s => s.slow 0) := by
  obtain ⟨K,hK,he⟩ := path_gap q.start 0
  refine pair_of ip.hR_inc_pos (fun s =>
    ⟨(s.root s.left).small.le,(s.root s.right).small.le⟩) hK ?_
  intro s
  rw [norm_sub_rev]
  exact (he s.trial _ s.closed).norm.trans (mul_le_mul_of_nonneg_left (q.floor s) hK.le)

lemma Aligned.inputs (q : Aligned H a err) :
    Inputs ip.rp.fc.fb.gp err (fun s => s.coord s.rank) (fun s => s.coord 0)
      (fun s => s.slow s.rank) (fun s => s.slow 0) := by
  refine ⟨q.coord.pair q.slow,fun s => ?_,fun s => ?_,regular_of ?_⟩
  · have hb := quarter_bound (point_mem (s.root s.left).toRootField)
    exact hb
  · have hb := quarter_bound (point_mem (s.root s.right).toRootField)
    exact hb
  intro j
  obtain ⟨C,hC,hb⟩ := moment_fields q.start j
  exact ⟨C,hC,fun s => (hb s s.right).slow⟩

lemma Aligned.fast (q : Aligned H a err) :
    paired err (fun s => s.fast s.rank) (fun s => s.fast 0) :=
  q.inputs.value q.power (by decide : 0 < 4) (surface_control ip.rp.fc.fb.hL _)
    (fast_bound ip.rp.fc.fb.hL _) (surface_comparison ip.rp.fc.fb.hL _)

end FoldExit.Remaining
