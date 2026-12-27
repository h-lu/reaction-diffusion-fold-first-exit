module

public import Solution.Remaining.RateQuotient

@[expose] public section

/-! # Common final time and the extra power available for reduced comparisons -/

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

def fine (p : Model) (n : ℕ) := 1/q p n^(p.h+1)

lemma fine_pos (p : Model) (n : ℕ) : 0 < fine p n := one_div_pos.mpr (pow_pos (q_pos _ _) _)
lemma fine_le (p : Model) (n : ℕ) : fine p n ≤ Correction.scale p n :=
  one_div_le_one_div_of_le (pow_pos (q_pos p n) _) (pow_le_pow_right₀ (q_ge_one p n) (Nat.le_succ _))

lemma fine_amplitude (p : Model) (n : ℕ) (I : Leakage.Branch) (hc : 0 ≤ C) :
    Recovery.amplitude p n (p.h+1) 0 I C ≤ (C+1)*fine p n := by
  rw [add_mul,one_mul]
  cases hi : I.idx with
  | none =>
    rw [affine_at_zero hi]
    exact le_add_of_nonneg_left (mul_nonneg hc (fine_pos _ _).le)
  | some i =>
    rw [rate_at_zero hi]
    exact add_le_add (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
      (pow_pos (q_pos p n) (p.h+1)) (pow_le_pow_right₀ (q_ge_one p n)
        (by omega : p.h+1 ≤ p.h+i+1))) hc) le_rfl

structure Trial (h : Setup ip B m E b θ I) where
  n : ℕ
  x : Input
  large : Leakage.Large p n
  member : x ∈ ball p B
  near : tiny p B.b b x

abbrev Trial.z (i : Trial h) (k : ℕ) := contact p k m i.x
abbrev Trial.finish (i : Trial h) := firstContact p m i.n i.x
abbrev Trial.precision (i : Trial h) := fine p i.n
abbrev Trial.atRank (i : Trial h) (k : ℕ) := offsetTime (i.z k) i.finish
abbrev Trial.path (i : Trial h) (k : ℕ) (t : ℝ) := (i.z k).path (i.atRank k t)
abbrev Trial.active (i : Trial h) (k : ℕ) := k = i.n ∨ k = 0

lemma Trial.valid (i : Trial h) (hk : i.active k) : i.finish ≤ (i.z k).T := by
  rcases hk with rfl|rfl
  · exact min_le_left _ _
  exact min_le_right _ _

lemma Trial.endpoints (i : Trial h) : B.b/2 < i.finish ∧ i.finish ≤ 1 :=
  common_time h.H i.member i.n

lemma Trial.admissible (i : Trial h) (ha : Slice H a) : a < i.finish :=
  ha.start.trans_lt (h.first i.member i.n)

lemma Trial.remaining (i : Trial h) (k : ℕ) (t : ℝ) :
    (i.z k).T - i.atRank k t = i.finish - t := by unfold atRank offsetTime; ring

lemma Trial.final (i : Trial h) (k : ℕ) : i.path k i.finish = (i.z k).v := by
  rw [path,atRank,offsetTime,add_sub_cancel]
  rfl

lemma Trial.in_range (i : Trial h) (hk : i.active k) (ht : t ∈ Icc a i.finish) :
    i.atRank k t ∈ Icc a (i.z k).T :=
  let hb := offset_bounds ht.2 (i.valid hk)
  ⟨ht.1.trans hb.1,hb.2⟩

lemma trial_data (h : Setup ip B m E b θ I) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ i : Trial h, DataGap ip i.n j (i.z i.n) (i.z 0) (C*i.precision) := by
  obtain ⟨A,hA,hb⟩ := bounded_clocks h.H h.smooth 2
  obtain ⟨K,hK,he⟩ := h.data j (p.h+1)
  refine ⟨K*(A+1),by positivity,?_⟩
  intro i
  have hn := i.large.two
  rw [mul_assoc]
  exact (he i.large hA.le (hb i.n (by omega)) i.x ⟨trivial,i.member⟩ i.near).mono
    (mul_le_mul_of_nonneg_left (fine_amplitude p i.n I hA.le) hK.le)

end FoldExit.Remaining
