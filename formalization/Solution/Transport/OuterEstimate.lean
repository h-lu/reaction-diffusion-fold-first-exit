module

public import Solution.Transport.OuterWeightDerivatives

@[expose] public section

/-! # Simultaneous field estimates up to the inner starting time -/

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

lemma Outer.start (q : Outer P M (θ/e)) (hs : SmallScale d e σ d.outerCost) :
    history P (θ/e) (c.width*outerA d P (θ/e)) ∧
    |da P (θ/e)| < outerA d P (θ/e) ∧ ‖dv P (θ/e)‖ < outerV d P (θ/e) ∧
    ‖du P (θ/e)‖ < c.width*outerA d P (θ/e) := by
  have hi := (q.size hs).order
  have hj := (q.size hs).major P.pos
  have hw := (show c.J*σ < (c.J+1)*σ from
    mul_lt_mul_of_pos_right (lt_add_one _) P.pos).trans_le (q.weight d).1
  have hd := (c.start P).2
  obtain ⟨hu,hv⟩ := field_dist.mp hd
  refine ⟨?_,(du_mean P _).trans_lt (hu.trans_lt (hw.trans_le hi)),
    hv.trans_lt hw,hu.trans_lt (hw.trans_le hj)⟩
  intro y hy
  rw [le_antisymm hy.2 hy.1]
  exact hd.mono (hw.le.trans hj)

lemma Outer.barrier (q : Outer P M t) (j : VelocityBounds ip.rp.fc C)
    (hm : outerThreshold h C ≤ M) (hs : SmallScale d e σ d.outerCost) :
    Barrier c C P (θ/e) t (outerA d P) (outerV d P) := by
  obtain ⟨hp,hb⟩ := (q.earlier (left_mem_Icc.mpr q.time.1)).start hs
  exact ⟨le_rfl,q.time.1,q.time.2,hp,hb,q.mono d,fun _ hx => (q.earlier hx).size hs,
    fun _ hx => (q.earlier hx).slow d,fun _ hx => (q.earlier hx).mean d j hm⟩

lemma history.mono (hh : history P t A) (ha : A ≤ K) : history P t K :=
  fun y hy => (hh y hy).mono ha

def compared (d : Factors c C) (P : Paths h l e σ) (t K : ℝ) :=
  |da P t| < d.F*(K*σ)/η e ∧ ‖dv P t‖ < K*σ ∧
    history P t (c.width*(d.F*(K*σ)/η e))

lemma Outer.compare (q : Outer P M t) (j : VelocityBounds ip.rp.fc C)
    (hm : outerThreshold h C ≤ M) (hs : SmallScale d e σ d.outerCost) (g : Ready P H) :
    compared d P t d.outerCost := by
  have hb := q.barrier j hm hs
  have hh := hb.terminal j g
  have hv := (q.weight d).2
  have ha : outerA d P t ≤ d.F*(d.outerCost*σ)/η e :=
    div_le_div₀ (mul_pos d.positive (mul_pos d.outer_pos P.pos)).le
      (mul_le_mul_of_nonneg_left hv d.positive.le) (Real.rpow_pos_of_pos P.param.1 _) q.radius.1
  exact ⟨hh.1.trans_le ha,hh.2.1.trans_le hv,(hb.past j g).mono
    (mul_le_mul_of_nonneg_left ha c.width_pos.le)⟩

lemma Outer.sharp (q : Outer P M t) (j : VelocityBounds ip.rp.fc C)
    (hm : outerThreshold h C ≤ M) (hs : SmallScale d e σ d.outerCost) (g : Ready P H) :
    |da P t| ≤ d.F*(d.outerCost*σ)/rad P t ∧ ‖dv P t‖ ≤ d.outerCost*σ ∧
    ‖gap P t‖ ≤ c.transverseBound*(2*d.outerCost*σ) := by
  have hb := q.barrier j hm hs
  have hh := hb.terminal j g
  have hv := (q.weight d).2
  have sz := q.size hs
  refine ⟨hh.1.le.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv d.positive.le) q.rad_pos.le),hh.2.1.le.trans hv,?_⟩
  exact (c.transverse g q.time ((norm_nonneg _).trans hh.2.2.le) (hb.past j g)).trans
    (mul_le_mul_of_nonneg_left (by linarith only [sz.small,sz.floor,hv]) c.transverse_pos.le)

end FoldExit.Transport
