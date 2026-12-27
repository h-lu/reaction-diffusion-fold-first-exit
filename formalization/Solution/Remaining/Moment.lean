module

public import Solution.Remaining.TranslatedFields

@[expose] public section

/-! # Two reduced fields at a common positive distance to contact -/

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

structure Moment (h : Setup ip B m E b θ I) (a : ℝ) where
  trial : Trial h
  pos : 0 < a
  time : ℝ
  valid : time ∈ Ico a trial.finish

abbrev Moment.rank (s : Moment h a) := s.trial.n
abbrev Moment.margin (s : Moment h a) := s.trial.finish-s.time
abbrev Moment.precision (s : Moment h a) := s.trial.precision
abbrev Moment.active (s : Moment h a) (k : ℕ) := s.trial.active k
abbrev Moment.slow (s : Moment h a) (k : ℕ) := s.trial.path k s.time
abbrev Moment.fast (s : Moment h a) (k : ℕ) := lowerAt ip k (s.slow k)
abbrev Moment.coord (s : Moment h a) (k : ℕ) := low ip k (s.slow k)
abbrev Moment.slope (s : Moment h a) (k : ℕ) := Remaining.slope ip k (s.slow k)
abbrev Moment.force (s : Moment h a) (k : ℕ) := slowAt ip k (s.slow k)
abbrev Moment.velocity (s : Moment h a) (k : ℕ) :=
  derivWithin (s.trial.path k) (Iic s.time) s.time

lemma Moment.left (s : Moment h a) : s.active s.rank := Or.inl rfl
lemma Moment.right (s : Moment h a) : s.active 0 := Or.inr rfl
lemma Moment.closed (s : Moment h a) : s.time ∈ Icc a s.trial.finish :=
  Ico_subset_Icc_self s.valid

lemma Moment.interval (s : Moment h a) : s.margin ∈ Ioc (0:ℝ) 1 :=
  ⟨sub_pos.mpr s.valid.2,(sub_le_self _ (s.pos.le.trans s.valid.1)).trans s.trial.endpoints.2⟩

lemma Moment.offset (s : Moment h a) (hk : s.active k) :
    s.trial.atRank k s.time ∈ Ioo 0 (s.trial.z k).T :=
  ⟨s.pos.trans_le (s.trial.in_range hk s.closed).1,
    sub_pos.mp ((s.trial.remaining k s.time).symm ▸ s.interval.1)⟩

lemma Moment.root (s : Moment h a) (hk : s.active k) : AtRoot ip k (s.slow k) := by
  have hr := input_red h.H k s.trial.member
  have ht := Ioo_subset_Ico_self (s.offset hk)
  exact ⟨hr.field _ (Ico_subset_Icc_self ht),hr.red.2.2.2.2.1 _ ht⟩

lemma Moment.lower (s : Moment h a) (hk : s.active k) :
    slopeFloor*Real.sqrt s.margin ≤ -s.slope k := by
  have hb := slope_lower h k s.trial.member (Ioo_subset_Icc_self (s.offset hk))
  change slopeFloor*Real.sqrt ((s.trial.z k).T-s.trial.atRank k s.time) ≤ -s.slope k at hb
  rwa [s.trial.remaining] at hb

lemma Moment.motion (s : Moment h a) (hk : s.active k) :
    proj k (s.velocity k) = s.velocity k ∧ lap p (s.slow k) (s.velocity k-s.force k) ∧
      HasDerivWithinAt (s.trial.path k) (s.velocity k) (Iic s.time) s.time := by
  obtain ⟨w,hp,hl,hd⟩ := (input_red h.H k s.trial.member).velocity (s.offset hk)
  have ht : HasDerivWithinAt (s.trial.atRank k) 1 (Iic s.time) s.time :=
    ((hasDerivAt_id' s.time).add_const _).hasDerivWithinAt
  have hm : MapsTo (s.trial.atRank k) (Iic s.time) (Iic (s.trial.atRank k s.time)) :=
    fun t hx => add_le_add_left (show t ≤ s.time from hx) ((s.trial.z k).T-s.trial.finish)
  have he : HasDerivWithinAt (s.trial.path k) w (Iic s.time) s.time :=
    (hd.scomp s.time ht hm).congr_deriv (one_smul _ w)
  rw [velocity,he.derivWithin (uniqueDiffWithinAt_Iic _)]
  exact ⟨hp,hl,he⟩

def budget (s : Moment h a) := s.precision + |s.coord s.rank-s.coord 0|

lemma Moment.precision_pos (s : Moment h a) : 0 < s.precision := fine_pos _ _
lemma Moment.budget_ge (s : Moment h a) : s.precision ≤ budget s :=
  le_add_of_nonneg_right (abs_nonneg _)

end FoldExit.Remaining
