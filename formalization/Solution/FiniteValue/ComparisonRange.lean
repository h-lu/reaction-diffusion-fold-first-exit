module

public import Solution.FiniteValue.CutoffScale

@[expose] public section

/-! # A uniform range of ranks and initial data for the finite part -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.FiniteValue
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
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}

structure RangeData (h : Setup ip B m E b θ I) where
  patch : Patch h
  start : ℝ
  threshold : ℝ
  cost : ℝ
  slice : Slice patch start
  pos : 0 < threshold
  bound : 0 < cost
  cutoff : threshold ≤ B.b/4
  ready : ∀ i : Trial h, tiny p B.b patch.d i.x → Correction.scale p i.n ≤ threshold →
    Ready patch start i
  initial : ∀ {f} (Q : Selection h f) (i : Trial h), Ready patch start i →
    Correction.scale p i.n ≤ threshold →
    ‖Q.path i i.n start-Q.path i 0 start‖ ≤ cost*Correction.scale p i.n

lemma range_exists (F : Upper.Context h) : Nonempty (RangeData h) := by
  obtain ⟨H⟩ := patch_exists F
  let a := min H.d θ / 2
  have hm := lt_min H.pos h.width.pos
  have ha : Slice H a := ⟨half_pos hm,(half_lt_self hm).le⟩
  have ht : 0 < H.d-a := sub_pos.mpr ((half_lt_self hm).trans_le (min_le_left _ _))
  obtain ⟨K,hK,hb⟩ := ready_of_scale ha
  obtain ⟨L,hL,A,hA,hi⟩ := ha.shifted_start
  have hd : 0 < B.b/4 := by linarith only [h.H.hb.1]
  let δ := min (B.b/4) (min ((H.d-a)/K) ((H.d-a)/L))
  refine ⟨⟨H,a,δ,A,ha,lt_min hd (lt_min (div_pos ht hK) (div_pos ht hL)),hA,
    min_le_left _ _,?_,?_⟩⟩
  · intro i hx hn
    apply hb i hx
    rw [← le_sub_iff_add_le',mul_comm]
    exact (le_div_iff₀ hK).mp (hn.trans ((min_le_right _ _).trans (min_le_left _ _)))
  intro f Q i r hn
  have hh : a+L*Correction.scale p i.n ≤ H.d := by
    rw [← le_sub_iff_add_le',mul_comm]
    exact (le_div_iff₀ hL).mp (hn.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [norm_sub_rev]
  exact hi i.large i.near (r.variation Q i.n) (r.variation Q 0) hh

structure Test (d : RangeData h) extends Trial h where
  small : tiny p B.b d.patch.d x
  high : Correction.scale p n ≤ d.threshold

variable {d₀ : RangeData h}

abbrev Test.rate (z : Test d₀) := Correction.scale p z.n

lemma Test.ready (z : Test d₀) : Ready d₀.patch d₀.start z.toTrial :=
  d₀.ready z.toTrial z.small z.high

lemma Test.cut (z : Test d₀) : z.precision^2 ≤ B.b/4 :=
  (pow_le_of_le_one (fine_pos p z.n).le (fine_one p z.n) (by decide : (2:ℕ) ≠ 0)).trans
    ((fine_le p z.n).trans (z.high.trans d₀.cutoff))

lemma Test.valid (z : Test d₀) : stop z.toTrial ∈ Ico d₀.start z.finish :=
  (stop_valid d₀.slice z.toTrial z.cut).2

end FoldExit.FiniteValue
