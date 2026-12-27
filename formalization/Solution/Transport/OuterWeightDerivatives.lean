module

public import Solution.Transport.OuterWeights

public section

/-! # Differential inequalities for the outer comparison weights -/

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

lemma Outer.rad_deriv (q : Outer P M t) :
    HasDerivAt (rad P) (-e/(2*rad P t)) t := by
  have hd := ((((hasDerivAt_id' t).const_mul e).const_sub P.z'.T).sqrt q.pos.ne')
  exact hd.congr_deriv (by rw [mul_one]; rfl)

lemma Outer.slow_deriv (q : Outer P M t) (d : Factors c C) :
    HasDerivAt (outerV d P) (e*(d.B₁/2*outerV d P t / rad P t)) t := by
  have hr := q.rad_pos
  have hd := (((q.rad_deriv.const_sub 1).const_mul d.B₁).exp).const_mul ((c.J+1)*σ)
  exact hd.congr_deriv (by unfold outerV; field_simp)

lemma Outer.slow (q : Outer P M t) (d : Factors c C) :
    ∃ u, HasDerivAt (outerV d P) u t ∧ e*(c.slowCost*outerA d P t) < u := by
  refine ⟨_,q.slow_deriv d,mul_lt_mul_of_pos_left ?_ P.param.1⟩
  rw [outerA,← mul_div_assoc,← mul_assoc]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right d.slow (outerV_pos d P t)) q.rad_pos

lemma Outer.mean (q : Outer P M t) (d : Factors c C) (j : VelocityBounds ip.rp.fc C)
    (hm : outerThreshold h C ≤ M) :
    ∃ u, HasDerivAt (outerA d P) u t ∧ tangent P t*outerA d P t+c.meanCost C*outerV d P t < u := by
  have hr := q.rad_pos
  have hp := P.param.1
  have hv := outerV_pos d P t
  have hf := d.positive
  have hb := d.pos
  refine ⟨_,((q.slow_deriv d).const_mul d.F).div q.rad_deriv hr.ne',lt_of_lt_of_le (b := (0:ℝ)) ?_ ?_⟩
  · have hx : tangent P t ≤ -dampingRate B.b*rad P t := outer_slope j P hm q.time q.left
    have ha : 0 < outerA d P t := div_pos (mul_pos hf hv) hr
    have hd : (-dampingRate B.b*rad P t)*outerA d P t =
        -(dampingRate B.b*d.F)*outerV d P t := by unfold outerA; field_simp
    have hy := mul_le_mul_of_nonneg_right hx ha.le
    rw [hd] at hy
    exact show _ < 0 by linarith only [hy,mul_lt_mul_of_pos_right d.damp hv]
  rw [neg_div, mul_neg,sub_neg_eq_add]
  positivity

end FoldExit.Transport
