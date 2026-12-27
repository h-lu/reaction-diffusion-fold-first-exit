module

public import Solution.Transport.InnerGrowth

public section

/-! # Continuing the simultaneous comparison across the fold -/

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

lemma CompactStep.barrier (q : CompactStep P K s t) (j : VelocityBounds ip.rp.fc C)
    (hs : SmallScale d e σ (d.innerCost K)) (h₀ : compared d P s d.outerCost) :
    Barrier c C P s t (innerA d K e σ s) (innerV d K e σ s) := by
  have hp := eta_positive P.param.1
  have hv : d.outerCost*σ < innerV d K e σ s s := by
    simpa [innerV] using mul_lt_mul_of_pos_right (lt_add_one d.outerCost) P.pos
  have ha : d.F*(d.outerCost*σ)/η e < innerA d K e σ s s :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hv d.positive) hp
  have hw := mul_lt_mul_of_pos_left ha c.width_pos
  have hu := (h₀.2.2.now q.start).1
  refine ⟨q.start,q.le,q.stop,h₀.2.2.mono hw.le,
    ⟨h₀.1.trans ha,h₀.2.1.trans hv,hu.trans_lt hw⟩,?_,fun _ hx => q.size j hs hx,
    fun _ hx => ⟨_,innerV_deriv _ _ _ _ _ _,q.slow j d hx⟩,
    fun _ hx => ⟨_,innerA_deriv _ _ _ _ _ _ P.param.1,q.mean j d hx⟩⟩
  intro x _ y _ hxy
  have hr := d.rate_pos j q.pos
  have ho := d.outer_pos
  have hσ := P.pos
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub hxy (le_refl s)) hp.le) hr.le))
      (show 0 ≤ (d.outerCost+1)*σ by positivity)) d.positive.le) hp.le

lemma CompactStep.compare (q : CompactStep P K s t) (j : VelocityBounds ip.rp.fc C)
    (hs : SmallScale d e σ (d.innerCost K)) (g : Ready P H)
    (h₀ : compared d P s d.outerCost) : compared d P t (d.innerCost K) := by
  have hb := q.barrier j hs h₀
  have hh := hb.terminal j g
  have hv := (q.weight j d (right_mem_Icc.mpr q.le)).2
  have ha : innerA d K e σ s t ≤ d.F*(d.innerCost K*σ)/η e :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv d.positive.le)
      (eta_positive P.param.1).le
  exact ⟨hh.1.trans_le ha,hh.2.1.trans_le hv,(hb.past j g).mono
    (mul_le_mul_of_nonneg_left ha c.width_pos.le)⟩

lemma cross_fold (q : Outer P M s) (r : CompactStep P K s t) (j : VelocityBounds ip.rp.fc C)
    (hm : outerThreshold h C ≤ M) (hs : SmallScale d e σ (d.innerCost K)) (g : Ready P H) :
    compared d P t (d.innerCost K) :=
  r.compare j hs g (q.compare j hm (hs.weaken P.pos
    ((lt_add_one d.outerCost).le.trans (d.cost_le j r.pos))) g)

end FoldExit.Transport
