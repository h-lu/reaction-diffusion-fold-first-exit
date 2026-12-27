module

public import Solution.Transport.ContactTest

@[expose] public section

/-! # Compatibility conditions for moving mean and slow field bounds -/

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

def Control.width (c : Control h l H) := 1+2*c.transverseBound+2*c.K
def Control.slowCost (c : Control h l H) := c.L*(1+c.width)
def Control.meanCost (c : Control h l H) (C : ℝ) := 2*C+2*c.reactionBound

lemma Control.width_one (c : Control h l H) : 1 ≤ c.width := by
  unfold width
  linarith only [c.transverse_pos,c.surface.one]

lemma Control.width_pos (c : Control h l H) : 0 < c.width := zero_lt_one.trans_le c.width_one

lemma Control.slow_pos (c : Control h l H) : 0 < c.slowCost :=
  mul_pos c.hl (add_pos one_pos c.width_pos)

lemma Control.mean_pos (c : Control h l H) (j : VelocityBounds ip.rp.fc C) :
    0 < c.meanCost C := by
  unfold meanCost
  linarith only [j.one,c.reaction_pos]

structure SizeConditions (c : Control h l H) (e σ a b : ℝ) : Prop where
  floor : σ ≤ b
  order : b ≤ a
  small : e*(c.width*a) ≤ b
  square : a^2 ≤ b

lemma SizeConditions.major {a b : ℝ} (q : SizeConditions c e σ a b) (hs : 0 < σ) :
    b ≤ c.width*a := q.order.trans (le_mul_of_one_le_left
      ((hs.le.trans q.floor).trans q.order) c.width_one)

lemma SizeConditions.fast {a b : ℝ} (q : SizeConditions c e σ a b) (hs : 0 < σ) :
    c.transverseBound*(σ+e*(c.width*a)) + c.K*(a+b) < c.width*a := by
  have hp := (hs.trans_le q.floor).trans_le q.order
  have hk := zero_lt_one.trans_le c.surface.one
  have hd := add_le_add (q.floor.trans q.order) (q.small.trans q.order)
  conv_rhs => unfold Control.width
  linarith only [hp,mul_le_mul_of_nonneg_left hd c.transverse_pos.le,
    mul_le_mul_of_nonneg_left q.order hk.le]

lemma SizeConditions.slow {a b : ℝ} (q : SizeConditions c e σ a b) :
    c.L*(σ+c.width*a) ≤ c.slowCost*a := by
  unfold Control.slowCost
  linarith only [mul_le_mul_of_nonneg_left (q.floor.trans q.order) c.hl.le]

lemma SizeConditions.mean {a b : ℝ} (q : SizeConditions c e σ a b)
    (j : VelocityBounds ip.rp.fc C) :
    C*(b+a^2)+c.reactionBound*(σ+e*(c.width*a)) ≤ c.meanCost C*b := by
  unfold Control.meanCost
  linarith only [mul_le_mul_of_nonneg_left q.square (zero_le_one.trans j.one),
    mul_le_mul_of_nonneg_left (add_le_add q.floor q.small) c.reaction_pos.le]

end FoldExit.Transport
