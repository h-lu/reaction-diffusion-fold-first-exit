module

public import Solution.Transport.BarrierScales

@[expose] public section

/-! # Weights for the integrable inverse square root singularity -/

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
variable {d : Factors c C}

def rad (P : Paths h l e σ) (x : ℝ) := Real.sqrt (remaining P x)

def outerV (d : Factors c C) (P : Paths h l e σ) (x : ℝ) :=
  ((c.J+1)*σ)*Real.exp (d.B₁*(1-rad P x))

def outerA (d : Factors c C) (P : Paths h l e σ) (x : ℝ) := d.F*outerV d P x / rad P x

structure Outer (P : Paths h l e σ) (M t : ℝ) : Prop where
  order : 1 ≤ M
  time : t ∈ Icc (θ/e) P.stop
  left : M*η e^2 ≤ remaining P t

lemma Outer.earlier (q : Outer P M t) (hs : s ∈ Icc (θ/e) t) : Outer P M s :=
  ⟨q.order,⟨hs.1,hs.2.trans q.time.2⟩,
    q.left.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hs.2 P.param.1.le) _)⟩

lemma Outer.pos (q : Outer P M t) : 0 < remaining P t :=
  (overlap_scale P.param.1 q.order q.left).1

lemma Outer.radius (q : Outer P M t) : η e ≤ rad P t ∧ rad P t ≤ 1 := by
  have hp := (P.since q.time).2
  have hη : 0 < η e := Real.rpow_pos_of_pos P.param.1 _
  have ht : remaining P t ≤ 1 := (sub_le_self _ (h.width.pos.le.trans hp)).trans P.second.time
  exact ⟨(Real.sqrt_sq hη.le).symm.le.trans (Real.sqrt_le_sqrt
    ((le_mul_of_one_le_left (sq_nonneg _) q.order).trans q.left)),
    Real.sqrt_le_one.mpr ht⟩

lemma Outer.rad_pos (q : Outer P M t) : 0 < rad P t := Real.sqrt_pos.mpr q.pos

lemma initial_factor (c : Control h l H) (hs : 0 < σ) : 0 < (c.J+1)*σ :=
  mul_pos (add_pos c.hj one_pos) hs

lemma Outer.weight (q : Outer P M t) (d : Factors c C) :
    (c.J+1)*σ ≤ outerV d P t ∧ outerV d P t ≤ d.outerCost*σ := by
  have hh := (initial_factor c P.pos).le
  refine ⟨le_mul_of_one_le_right hh (Real.one_le_exp_iff.mpr
    (mul_nonneg d.pos.le (sub_nonneg.mpr q.radius.2))),?_⟩
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right d.pos.le (sub_le_self _ q.rad_pos.le))) hh).trans_eq
      (by unfold Factors.outerCost; ring)

lemma outerV_pos (d : Factors c C) (P : Paths h l e σ) (t : ℝ) : 0 < outerV d P t :=
  mul_pos (initial_factor c P.pos) (Real.exp_pos _)

lemma Outer.size (q : Outer P M t) (hs : SmallScale d e σ d.outerCost) :
    SizeConditions c e σ (outerA d P t) (outerV d P t) := by
  have hw := q.weight d
  have hj := c.hj
  refine d.size P.param.1 P.pos hs.field
    ((le_mul_of_one_le_left P.pos.le (by linarith only [hj])).trans hw.1)
    ((mul_le_mul_of_nonneg_left hw.2 (sq_nonneg _)).trans hs.ratio) q.radius.1 q.radius.2

lemma Outer.mono (q : Outer P M t) (d : Factors c C) :
    MonotoneOn (outerA d P) (Icc (θ/e) t) := by
  intro x hx y hy hxy
  have hr : rad P y ≤ rad P x :=
    Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy P.param.1.le) _)
  have hs : outerV d P x ≤ outerV d P y :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hr _) d.pos.le)) (initial_factor c P.pos).le
  exact div_le_div₀ (mul_pos d.positive (outerV_pos d P y)).le
    (mul_le_mul_of_nonneg_left hs d.positive.le) (q.earlier hy).rad_pos hr

end FoldExit.Transport
