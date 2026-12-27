module

public import Solution.Transport.InstantaneousError

@[expose] public section

/-! # Height of the moving lower root on the entire outer comparison interval -/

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

def heightFraction (b : ℝ) := min (b/4) (1/8)

lemma height_pos (hb : 0 < b) : 0 < heightFraction b := by
  unfold heightFraction
  positivity

lemma entry_height (q : Entry S J q₀ n e x z r) (c : LagConstants ip D J S.I S.Y)
    (ht : t ∈ Ioc 0 r.t) (hr : c.M*η e^2 ≤ z.T-e*t) :
    heightFraction B.b*(z.T-e*t) ≤ (buildChart ip.rp.fc n).height (r.v t) := by
  have hp := (overlap_scale q.he.1 c.hM hr).1
  by_cases hs : B.b/4 ≤ e*t
  · have hj := q.join ht.2 hs
    have hh := (hj.tracking c q.tube hr t (right_mem_Icc.mpr hj.hst)).2.2.2.2.2.2.1
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans
      (by linarith only [hh])
  obtain ⟨hu,hv⟩ := q.stopped.mild ht.2
  have hh := (S.strip n q.red q.he ht.1 (by linarith only [hs,q.hb.1]) hu hv
    (q.init.trans (min_le_left _ _)) t (right_mem_Icc.mpr ht.1.le)).2.1
  have hd : z.T-e*t ≤ 1 := (sub_le_self _ (mul_pos q.he.1 ht.1).le).trans q.time
  exact (mul_le_of_le_one_right (height_pos q.hb.1).le hd).trans
    ((min_le_left _ _).trans hh)

def dampingRate (b : ℝ) := (5/12)*Real.sqrt (4/11)*Real.sqrt (heightFraction b)/2

lemma damping_pos (hb : 0 < b) : 0 < dampingRate b := by
  have := height_pos hb
  unfold dampingRate
  positivity

lemma lower_damping (hb : 0 < b) (hon : onLower p 0 (chart ip) v)
    (hh : heightFraction b*R ≤ (chart ip).height v) :
    2*dampingRate b*Real.sqrt R ≤ -slope ip ((chart ip).low v) v := by
  have hs := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_mul (height_pos hb).le] at hs
  unfold dampingRate
  refine le_trans ?_ (speed_deriv_a_lower_bounds ip.rp.fc 0 hon).1
  change _ ≤ 5/12 * Real.sqrt (4/11) * Real.sqrt ((chart ip).height v)
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 5/12*Real.sqrt (4/11) by positivity)]

lemma at_lower (c : VelocityBounds ip.rp.fc C) (hon : onLower p 0 (chart ip) v)
    (hu : |avg u| < ip.R_inc) (hv : ‖v‖ < ip.R_inc) :
    |slope ip (avg u) v-slope ip ((chart ip).low v) v| ≤ C*‖u-(chart ip).lower v‖ := by
  have hx := in_domain ip hu hv
  have hy : |(chart ip).low v| < ip.rp.fc.A_c := hon.2.1
  have hz : ((chart ip).low v,v) ∈ Inner.domain ip.rp.fc.fb.gp :=
    domain_iff.mpr ⟨by
      change |(chart ip).low v| < _
      linarith only [hy,ip.rp.fc.hA_eq,ip.rp.fc.fb.hA₀_pos,ip.rp.fc.fb.hA₀_le],
      (domain_iff.mp hx).2⟩
  refine (slope_change c hx hz).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans c.one))
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_eq_left (norm_nonneg _)]
  exact lag_by_distance ip 0 u v hv

end FoldExit.Transport
