module

public import Solution.Transport.InnerWeights

public section

/-! # The compact inner time scale controls both differential inequalities -/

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

lemma innerV_deriv (d : Factors c C) (K e σ s t : ℝ) :
    HasDerivAt (innerV d K e σ s) (d.rate K*η e*innerV d K e σ s t) t :=
  ((((((hasDerivAt_id' t).sub_const s).const_mul (η e)).const_mul (d.rate K)).exp).const_mul
    ((d.outerCost+1)*σ)).congr_deriv (by unfold innerV; ring)

lemma innerA_deriv (d : Factors c C) (K e σ s t : ℝ) (he : 0 < e) :
    HasDerivAt (innerA d K e σ s) (d.rate K*d.F*innerV d K e σ s t) t := by
  have hp := eta_positive he
  exact (((innerV_deriv d K e σ s t).const_mul d.F).div_const (η e)).congr_deriv
    (by field_simp)

lemma CompactStep.slow (q : CompactStep P K s t) (j : VelocityBounds ip.rp.fc C)
    (d : Factors c C) (hx : T ∈ Icc s t) :
    e*(c.slowCost*innerA d K e σ s T) < d.rate K*η e*innerV d K e σ s T := by
  have hp := eta_positive P.param.1
  have hv := P.pos.trans_le (q.weight j d hx).1
  have hl : c.slowCost*d.F < d.rate K := by
    unfold Factors.rate
    linarith only [c.mean_pos j,q.pos]
  have hx' := mul_lt_mul_of_pos_right
    ((mul_le_of_le_one_right (mul_pos c.slow_pos d.positive).le (eta_unit P)).trans_lt hl)
      (mul_pos hp hv)
  unfold innerA
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ hp]
  have hh := congrArg (fun y => y*(c.slowCost*(d.F*innerV d K e σ s T))) (eta_cube P.param.1)
  linarith only [mul_lt_mul_of_pos_right hx' hp,hh]

lemma CompactStep.mean (q : CompactStep P K s t) (j : VelocityBounds ip.rp.fc C)
    (d : Factors c C) (hx : T ∈ Icc s t) :
    tangent P T*innerA d K e σ s T + c.meanCost C*innerV d K e σ s T <
      d.rate K*d.F*innerV d K e σ s T := by
  have hp := eta_positive P.param.1
  have hv := P.pos.trans_le (q.weight j d hx).1
  have ha := div_pos (mul_pos d.positive hv) hp
  have hd := mul_le_mul_of_nonneg_right (q.slope T hx) ha.le
  rw [mul_assoc K, mul_div_cancel₀ _ hp.ne'] at hd
  have hb : K*d.F+c.meanCost C < d.rate K*d.F := by
    have hh := le_mul_of_one_le_right (c.mean_pos j).le d.one
    have hr := mul_pos (mul_pos c.slow_pos d.positive) d.positive
    unfold Factors.rate
    linarith only [hh,hr,d.one]
  unfold innerA
  linarith only [hd,mul_lt_mul_of_pos_right hb hv]

end FoldExit.Transport
