module

public import Solution.Transport.PathCoordinates

@[expose] public section

/-! # Comparison of mean derivatives with no additive error at coincident fields -/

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

def Control.reactionBound (c : Control h l H) :=
  μ p 1/8*c.transverseBound + 3*H.Fbound*c.Y*c.K

lemma Control.reaction_pos (c : Control h l H) : 0 < c.reactionBound := by
  have := H.hF
  have := zero_lt_one.trans_le c.pair.one
  have := zero_lt_one.trans_le c.surface.one
  have := c.transverse_pos
  have := mu_pos ip.rp.fc.fb.hL one_pos
  unfold reactionBound
  positivity

lemma Control.reaction (c : Control h l H) (g : Ready P H) (ht : t ∈ Icc (θ/e) P.stop)
    (ha : 0 ≤ A) (hh : history P t A) :
    |avg (inc ip e (P.run.u t) (P.run.v t))-avg (inc ip e (P.full.u t) (P.full.v t))| ≤
      c.reactionBound*(σ+e*A) := by
  obtain ⟨q,q'⟩ := c.pair.shadows g ht
  obtain ⟨hu,hv⟩ := hh.now ht.1
  have hd := q.reaction q' c.surface H hu hv
  refine ((lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0)
    (inc ip e (P.run.u t) (P.run.v t)-inc ip e (P.full.u t) (P.full.v t)) 0).trans hd).trans ?_
  rw [reactionBound,add_mul _ _ (σ+e*A),mul_assoc (μ p 1/8)]
  refine add_le_add (mul_le_mul_of_nonneg_left (c.transverse g ht ha hh)
    (div_nonneg (mu_nonneg p 1) (by norm_num))) ?_
  have := H.hF
  have := zero_lt_one.trans_le c.pair.one
  have := zero_lt_one.trans_le c.surface.one
  linarith only [mul_nonneg (show 0 ≤ 3*H.Fbound*c.Y*c.K by positivity) P.pos.le]

lemma Control.mean_rate (c : Control h l H) (j : VelocityBounds ip.rp.fc C)
    (g : Ready P H) (ht : t ∈ Icc (θ/e) P.stop) (ha : 0 ≤ A) (hh : history P t A) :
    ∃ d, HasDerivWithinAt (da P) d (Iic t) t ∧
      |d-tangent P t*da P t| ≤ C*(‖dv P t‖+|da P t|^2)+c.reactionBound*(σ+e*A) := by
  obtain ⟨q,q'⟩ := c.pair.shadows g ht
  obtain ⟨⟨a⟩,⟨b⟩⟩ := c.pair.motion g ht
  refine ⟨_,(mean_fast a.fast a.lapU).sub (mean_fast b.fast b.lapU),?_⟩
  rw [mean_split ip P.n,mean_split ip 0,add_sub_add_comm,add_sub_right_comm,mul_add]
  exact (abs_add_le _ _).trans
    (add_le_add (speed_linear j q.path q'.path) (c.reaction g ht ha hh))

end FoldExit.Transport
