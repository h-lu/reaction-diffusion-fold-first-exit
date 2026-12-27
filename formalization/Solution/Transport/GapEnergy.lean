module

public import Solution.Transport.PairControl

@[expose] public section

/-! # Energy estimate for the difference of the two transverse residuals -/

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

def Control.cost (c : Control h l H) := changeCost H.Fbound c.Y c.K c.L c.M

lemma Control.cost_pos (c : Control h l H) : 0 < c.cost := by
  have := H.hF
  have := zero_lt_one.trans_le c.pair.one
  have := zero_lt_one.trans_le c.surface.one
  have := c.hl
  have := c.hm
  unfold cost changeCost
  positivity

lemma Control.test (c : Control h l H) (g : Ready P H) (ht : t ∈ Icc (θ/e) P.stop)
    (ha : 0 ≤ A) (hh : history P t A) :
    ∃ d, HasDerivWithinAt (gap P) d (Iic t) t ∧
      inner ℝ d (gap P t) ≤ -(μ p 1/2)*‖gap P t‖^2 + c.cost*loss e σ A*‖gap P t‖ := by
  obtain ⟨q,q'⟩ := c.pair.shadows g ht
  obtain ⟨⟨a⟩,⟨b⟩⟩ := c.pair.motion g ht
  obtain ⟨U,hu,hl⟩ := q.equation a.fast a.lapU a.slow
  obtain ⟨V,hv,hl'⟩ := q'.equation b.fast b.lapU b.slow
  have ht' := lap_subtract hl hl'
  rw [sub_sub_sub_comm U] at ht'
  refine ⟨_,hu.sub hv,normal_energy ?_ ht' ?_⟩
  · exact sub_eq_zero.mpr (q.mean.trans q'.mean.symm)
  obtain ⟨hf,hs⟩ := hh.now ht.1
  have hd := q.forcing_change q' c.surface H hf hs b.bound (c.velocity P ht ha hh a b)
    (c.tail P ht)
  exact hd.trans (add_le_add le_rfl (change_cost P.param.1.le P.pos.le ha H.hF.le
    (zero_le_one.trans c.pair.one) (zero_le_one.trans c.surface.one) c.hl.le c.hm.le))

lemma Control.decay (c : Control h l H) (g : Ready P H) (ht : t ∈ Icc (θ/e) P.stop)
    (ha : 0 ≤ A) (hh : history P t A) :
    ‖gap P t‖ ≤ (1+c.K)*c.J*σ+c.cost*loss e σ A/(μ p 1/2) := by
  have hp := ip.rp.fc.fb.hL
  have hd := mul_nonneg c.cost_pos.le (loss_nn P.param.1.le P.pos.le ha)
  have ht' : ∀ s ∈ Ioc (θ/e) t, ∃ d, HasDerivWithinAt (gap P) d (Iic s) s ∧
      inner ℝ d (gap P s-0) ≤ -(μ p 1/2)*‖gap P s-0‖^2 + c.cost*loss e σ A*‖gap P s-0‖ := by
    simp only [sub_zero]
    exact fun s hs => c.test g ⟨hs.1.le,hs.2.trans ht.2⟩ ha (hh.shrink hs.2)
  have hx := normal_decay hp ht.1 hd (gap_continuous P ht) ht'
  rw [sub_zero,sub_zero] at hx
  refine hx.trans (add_le_add (le_trans ?_ (c.initial g)) le_rfl)
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos (mu_pos hp one_pos)).le)
      (sub_nonneg.mpr ht.1)))

def Control.transverseBound (c : Control h l H) :=
  (1+c.K)*c.J+2*c.cost/(μ p 1/2)

lemma Control.transverse_pos (c : Control h l H) : 0 < c.transverseBound := by
  have := zero_lt_one.trans_le c.surface.one
  have := c.hj
  have := c.cost_pos
  have := mu_pos ip.rp.fc.fb.hL one_pos
  unfold transverseBound
  positivity

lemma Control.transverse (c : Control h l H) (g : Ready P H) (ht : t ∈ Icc (θ/e) P.stop)
    (ha : 0 ≤ A) (hh : history P t A) :
    ‖gap P t‖ ≤ c.transverseBound*(σ+e*A) := by
  have he := P.param.1
  have hk := zero_lt_one.trans_le c.surface.one
  have hj := c.hj
  have hm := mu_pos ip.rp.fc.fb.hL one_pos
  have hx := (loss_le (A := A) P.unit P.pos.le g.unit).trans
    (show 2*σ+e*A ≤ 2*(σ+e*A) by linarith only [mul_nonneg he.le ha])
  refine (c.decay g ht ha hh).trans ?_
  rw [transverseBound,add_mul _ _ (σ+e*A)]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg he.le ha))
    (show 0 ≤ (1+c.K)*c.J by positivity)) ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx c.cost_pos.le)
    (half_pos hm).le).trans_eq (by ring)

end FoldExit.Transport
