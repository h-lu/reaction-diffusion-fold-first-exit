module

public import Solution.Transport.ProfileComparison

@[expose] public section

/-! # Compatible scales for the outer and inner time intervals -/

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

structure Factors (c : Control h l H) (C : ℝ) where
  F : ℝ
  B₁ : ℝ
  one : 1 ≤ F
  pos : 0 < B₁
  damp : c.meanCost C < dampingRate B.b*F
  slow : c.slowCost*F < B₁/2

lemma factors_exist (c : Control h l H) (j : VelocityBounds ip.rp.fc C) :
    Nonempty (Factors c C) := by
  have hd := damping_pos h.H.hb.1
  have hm := c.mean_pos j
  let F := 1+c.meanCost C/dampingRate B.b
  have ho : 1 ≤ F := le_add_of_nonneg_right (by positivity)
  have hf := zero_lt_one.trans_le ho
  have hs := c.slow_pos
  refine ⟨⟨F,2*(c.slowCost*F)+1,ho,by positivity,?_,by linarith⟩⟩
  unfold F
  rw [mul_add,mul_div_cancel₀ _ hd.ne',mul_one]
  exact lt_add_of_pos_left _ hd

variable {d : Factors c C}
lemma Factors.positive (d : Factors c C) : 0 < d.F := zero_lt_one.trans_le d.one

lemma Factors.size (d : Factors c C) (he : 0 < e) (hs : 0 < σ)
    (hc : c.width*d.F*η e^2 ≤ 1)
    (ha : σ ≤ A) (hb : d.F^2*A ≤ η e^2)
    (hL : η e ≤ L) (hl : L ≤ 1) :
    SizeConditions c e σ (d.F*A/L) A := by
  have hp : 0 < η e := Real.rpow_pos_of_pos he _
  have hL' := hp.trans_le hL
  have hf := d.positive
  have hA := hs.trans_le ha
  have h₀ : e*(c.width*d.F) ≤ L := by
    linarith only [mul_le_mul_of_nonneg_right hc hp.le,hL,
      congrArg (fun x => x*(c.width*d.F)) (eta_cube he)]
  refine ⟨ha,(le_div_iff₀ hL').mpr ((mul_le_of_le_one_right hA.le hl).trans
    (le_mul_of_one_le_left hA.le d.one)),?_,?_⟩
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hL']
    linarith only [mul_le_mul_of_nonneg_right h₀ hA.le]
  rw [div_pow,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (hb.trans (pow_le_pow_left₀ hp.le hL 2)) hA.le]

def Factors.outerCost (d : Factors c C) := (c.J+1)*Real.exp d.B₁

lemma Factors.outer_gt (d : Factors c C) : c.J < d.outerCost := by
  have := c.hj
  exact lt_of_lt_of_le (lt_add_one c.J) (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr d.pos.le))

lemma Factors.outer_pos (d : Factors c C) : 0 < d.outerCost := c.hj.trans d.outer_gt

structure SmallScale (d : Factors c C) (e σ K : ℝ) : Prop where
  field : c.width*d.F*η e^2 ≤ 1
  ratio : d.F^2*(K*σ) ≤ η e^2

lemma SmallScale.weaken (q : SmallScale d e σ K) (hs : 0 < σ) (hl : L ≤ K) :
    SmallScale d e σ L :=
  ⟨q.field,(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hs.le)
    (sq_nonneg _)).trans q.ratio⟩

end FoldExit.Transport
