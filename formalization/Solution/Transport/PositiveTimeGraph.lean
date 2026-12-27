module

public import Solution.Transport.SourceRemainder
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Transverse bounds from any fixed positive slow time -/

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

lemma exponential_entry (hb : 0 < b) (hθ : 0 < θ) (he : 0 < e) (ht : θ ≤ e*t) :
    Real.exp (-Real.sqrt b*t) ≤ (Real.sqrt b*θ)⁻¹ * e := by
  have hr := Real.sqrt_pos.mpr hb
  rw [neg_mul,Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (by positivity),inv_mul_le_iff₀
    (Real.exp_pos _)]
  have hx := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (Real.sqrt b*t)) he.le
  linarith only [hx,mul_le_mul_of_nonneg_left ht hr.le,he]

def tubeCost (S : StripData ip D B.b) (θ : ℝ) :=
  max S.Y (3*((Real.sqrt B.b*θ)⁻¹*(B.ρ/4)+S.W))

lemma entry_distance (q : Entry S J q₀ n e x z r) (hθ : 0 < θ)
    (ht : t ∈ Icc 0 r.t) (hs : θ ≤ e*t) :
    ‖r.u t - (buildChart ip.rp.fc n).U (avg (r.u t)) (r.v t)‖ ≤ tubeCost S θ*e := by
  by_cases h : B.b/4 ≤ e*t
  · have hj := q.join ht.2 h
    exact (hj.transv _ (right_mem_Icc.mpr hj.hst)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) q.he.1.le)
  have hp := q.hρ
  have hh := mul_le_mul_of_nonneg_right (exponential_entry q.hb.1 hθ q.he.1 hs)
    (show 0 ≤ B.ρ/4 by positivity)
  have ht' := (q.strip ht (by linarith only [h,q.hb.1])).2.2.1
  refine (transverse_by_distance ip n _ _ (q.small_fields _ ht).2).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) q.he.1.le))
  linarith only [hh,ht']

lemma entry_domain (q : Entry S J q₀ n e x z r) (ht : t ∈ Icc 0 r.t) :
    (avg (r.u t),r.v t) ∈ Inner.domain ip.rp.fc.fb.gp ∧ ‖refU ip (r.u t) (r.v t)‖ < ip.R_inc := by
  obtain ⟨hu,hv⟩ := q.stopped.small t ht
  have ha : |avg (r.u t)| < D.R :=
    ((lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) _ 0).trans_lt hu).trans_le S.hRD
  exact ⟨in_domain ip (ha.trans_le D.hinc) (hv.trans_le (S.hRD.trans D.hinc)),
    D.graph 0 ha (hv.trans_le S.hRD)⟩

lemma rem_continuous (q : Entry S J q₀ n e x z r) :
    ContinuousOn (remPath ip r) (Icc 0 r.t) := by
  obtain ⟨hu,hv⟩ := q.stopped.mild le_rfl
  have hx := (avgCLM.continuous.comp_continuousOn hu.2.1).prodMk hv.2.1
  refine hu.2.1.sub (g := fun t => refU ip (r.u t) (r.v t)) ?_
  intro t ht
  have hd := hist_mem.mp (domain_hist (entry_domain q ht).1)
  exact (contDiffAt_graphU_five ip.rp.fc.fb.hL ip.rp.fc.fb.gp 0 (avg (r.u t)) hd).continuousAt.comp_continuousWithinAt
    (f := fun s => (avg (r.u s),r.v s)) (hx t ht)

end FoldExit.Transport
