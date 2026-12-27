module

public import Solution.Transport.PositiveTimeGraph

@[expose] public section

/-! # Full surface estimates on the common physical time interval -/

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

structure Ready (P : Paths h l e σ) (H : OperatorWindow ip) : Prop where
  small : e < ip.R_inc
  velocity : e < H.E
  time : e ≤ θ/2
  cost : σ^2 ≤ e

lemma Ready.unit (g : Ready P H) : σ ≤ 1 := by nlinarith only [g.cost,P.unit]

lemma Paths.times (P : Paths h l e σ) (ht : t ∈ Icc (θ/e) P.stop) :
    t ∈ Ioc 0 P.run.t ∧ t ∈ Ioc 0 P.full.t := by
  have hp := (div_pos h.width.pos P.param.1).trans_le ht.1
  exact ⟨⟨hp,(le_min_iff.mp ht.2).1⟩,hp,(le_min_iff.mp ht.2).2⟩

lemma Ready.two (g : Ready P H) (ht : t ∈ Icc (θ/e) P.stop) : 2 ≤ t :=
  le_trans ((le_div_iff₀ P.param.1).mpr (by linarith only [g.time])) ht.1

lemma entry_shadow (q : Entry S J q₀ n e x z r) (he : e < ip.R_inc) (hθ : 0 < θ)
    (ht : t ∈ Icc 0 r.t) (hs : θ ≤ e*t) (hy : 1 ≤ Y) (hc : tubeCost S θ + K ≤ Y)
    (hd : ‖(buildChart ip.rp.fc n).U (avg (r.u t)) (r.v t) - refU ip (r.u t) (r.v t)‖ ≤ K*e) :
    Shadow ip e (r.u t) (r.v t) Y := by
  obtain ⟨hu,hv⟩ := q.small_fields _ ht
  obtain ⟨ha,hb⟩ := entry_domain q ht
  refine ⟨⟨q.he.1,he⟩,ha,hu,hv,hb,?_,hy⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (entry_distance q hθ ht hs) hd).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hc q.he.1.le))

structure PairBounds (h : Setup ip B m E b θ I) (l : ℕ) (H : OperatorWindow ip)
    (Y : ℝ) : Prop where
  one : 1 ≤ Y
  velocity : H.V*(1+θ⁻¹) ≤ Y
  shadows : ∀ {e σ : ℝ} {P : Paths h l e σ}, Ready P H → ∀ {t}, t ∈ Icc (θ/e) P.stop →
    Shadow ip e (P.run.u t) (P.run.v t) Y ∧ Shadow ip e (P.full.u t) (P.full.v t) Y

lemma pair_bounds (h : Setup ip B m E b θ I) (l : ℕ) (H : OperatorWindow ip) :
    ∃ Y, PairBounds h l H Y := by
  obtain ⟨C,hc,hb⟩ := positive_fields h.smooth ⟨h.width.pos,h.width.one⟩ (2*(2*l))
  obtain ⟨K,hk,hg⟩ := SmoothGraph.graph_comparison ip.rp.fc.fb.hL ip.rp.fc.fb.gp
    (2*l) C hc.le
  let Y := max 1 (max (H.V*(1+θ⁻¹)) (tubeCost h.S θ + K))
  have hy : 1 ≤ Y := le_max_left _ _
  have hj : tubeCost h.S θ + K ≤ Y := le_max_of_le_right (le_max_right _ _)
  refine ⟨Y,hy,le_max_of_le_right (le_max_left _ _),?_⟩
  intro e σ P g t ht
  obtain ⟨h₁,h₂⟩ := P.times ht
  have ha := (P.since ht).2
  have h₃ := Ioc_subset_Icc_self h₁
  have hr : ‖P.run.v t‖ ≤ ip.rp.fc.fb.gp.R_g / 2 :=
    (SmoothGraph.quarter_bound (entry_domain P.first h₃).1).trans
      (by linarith only [ip.rp.fc.fb.gp.hR_pos])
  have hd := (hg P.n (avg (P.run.u t)) _ hr (hb P.n _ P.member.2 _ P.param t h₃ ha).slow).trans
    ((P.tail_square hk).trans (mul_le_mul_of_nonneg_left g.cost hk))
  refine ⟨entry_shadow P.first g.small h.width.pos h₃ ha hy hj ?_,
    entry_shadow P.second g.small h.width.pos (Ioc_subset_Icc_self h₂) ha hy hj ?_⟩
  · unfold refU Chart.U
    rw [add_sub_add_left_eq_sub]
    exact hd
  change ‖refU ip (P.full.u t) (P.full.v t)-refU ip (P.full.u t) (P.full.v t)‖ ≤ _
  rw [sub_self,norm_zero]
  exact mul_nonneg hk P.param.1.le

end FoldExit.Transport
