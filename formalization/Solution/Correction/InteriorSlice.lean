module

public import Solution.Correction.VariationGap

@[expose] public section

/-! # Shrinking the restart time inside the stable patch -/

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
variable {P' : ℝ → X}

open FoldExit.Leakage FoldExit.Recovery

def Slice (H : Patch h) (a : ℝ) := a ∈ Ioc 0 (min H.d θ)

lemma Slice.pos (ha : Slice H a) : 0 < a := ha.1
lemma Slice.stop (ha : Slice H a) : a ≤ H.d := ha.2.trans (min_le_left _ _)
lemma Slice.start (ha : Slice H a) : a ≤ θ := ha.2.trans (min_le_right _ _)

lemma Slice.half (ha : Slice H a) : Slice H (a/2) :=
  ⟨half_pos ha.1,(half_le_self ha.1.le).trans ha.2⟩

lemma Slice.width (ha : Slice H a) : Width (damping p B) h.L h.d₀ a := by
  have hl := h.W.bound.pos
  have hc := coupling_ge h.W.slope hl.le
  refine ⟨ha.1,ha.start.trans h.width.one,ha.start.trans h.width.window,?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha.start hl.le)
    (by linarith only [hc] : 0 ≤ coupling (damping p B) h.L+1)).trans h.width.absorb

lemma Slice.regular (ha : Slice H a) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ {n x t}, OnPatch H n x t → a ≤ t → ∀ i,
      Fields p j (fastPath ip m i x t) (slowPath p m i x t) A := by
  obtain ⟨A,hA,hb⟩ := reduced_regularity h.H h.smooth ⟨ha.1,ha.width.one⟩
    (ha.start.trans h.time.2) j
  exact ⟨A,hA,fun r ht i => hb i _ r.member _
    ⟨r.time.1,r.time.2.trans (H.stop i r.member).le⟩ ht⟩

structure Interior (H : Patch h) (a : ℝ) (n : ℕ) (x : Input) (t : ℝ) : Prop
    extends OnPatch H n x t where
  start : a ≤ t
  small : tiny p B.b b x
  large : Leakage.Large p n

lemma Interior.lower (r : Interior H a n x t) (hs : s ≤ a) : Interior H s n x t :=
  ⟨r.toOnPatch,hs.trans r.start,r.small,r.large⟩

lemma zero_rate_bound (p : Model) (I : Branch) (hc : 0 ≤ C) (n : ℕ) :
    Recovery.amplitude p n p.h 0 I C ≤ (C+1)*scale p n := by
  rw [add_mul,one_mul]
  cases hi : I.idx with
  | none =>
    rw [affine_at_zero hi]
    exact le_add_of_nonneg_left (mul_nonneg hc (scale_pos _ _).le)
  | some i =>
    rw [rate_at_zero hi]
    exact add_le_add (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
      (pow_pos (q_pos p n) p.h) (pow_le_pow_right₀ (q_ge_one p n) (by omega : p.h ≤ p.h+i+1))) hc)
      le_rfl

lemma Slice.slow_gap (ha : Slice H a) (j : ℕ) :
    ∃ L > (0:ℝ), ∀ {n x t}, Interior H a n x t → Sob p j (diffSlow p m n x t) (L*scale p n) := by
  obtain ⟨C,hc,hb⟩ := bounded_clocks h.H h.smooth 2
  obtain ⟨M,hm,he⟩ := reduced_common h.W h.H h.hh h.heR h.smooth ha.width j p.h
  refine ⟨M*(C+1),by positivity,?_⟩
  intro n x t r
  have hn := r.large.two
  have ht : t ≤ firstContact p m n x :=
    le_min (r.time.2.trans (H.stop n r.member).le) (r.time.2.trans (H.stop 0 r.member).le)
  rw [mul_assoc]
  exact (he r.large hc.le (hb n (by omega)) x ⟨trivial,r.member⟩ (tiny_mono r.small h.shrink)
    t ⟨r.start,ht⟩).mono (mul_le_mul_of_nonneg_left (zero_rate_bound _ _ hc.le n) hm.le)

end FoldExit.Correction
