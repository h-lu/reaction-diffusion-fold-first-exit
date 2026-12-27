module

public import Solution.Analytic.WindowDistance

@[expose] public section

/-! # Paired times, fields, velocities and mean coordinates at the exponential scale -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
variable {Y Y' W : ℝ × X} {F₀ : ℝ × X → ℝ} {ρ : ℝ}
open FoldExit.CoeffError

structure Rates (h : Setup ip B m E b θ I) (N : ℕ) where
  win : Window h
  K : ℝ
  pos : 0 < K
  dist : ∀ i : Test h N, distanceAt ip.rp.fc i.n i.z i.z' ≤ K*i.scale

lemma Rates.times (H : Rates h N) :
    paired Test.scale (fun i : Test h N => i.z.T) (fun i => i.z'.T) := by
  refine pair_of one_pos ?_ H.pos ?_
  · intro i
    have ht (n : ℕ) : ‖(contact p n m i.x).T‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (input_red h.H n i.member).red.1.le]
      exact (h.H.entry n i.x i.member _ ⟨half_pos h.H.hE,half_lt_self h.H.hE⟩).time
    exact ⟨ht i.n,ht 0⟩
  intro i
  rw [Real.norm_eq_abs]
  exact (i.increments (H.dist i)).1

lemma Rates.fields (H : Rates h N) :
    paired Test.scale (fun i : Test h N => i.z.v) (fun i => i.z'.v) :=
  pair_of ip.hR_inc_pos (fun i =>
    ⟨(contact_equilibrium (input_red h.H i.n i.member)).slow.le,
      (contact_equilibrium (input_red h.H 0 i.member)).slow.le⟩) H.pos
        fun i => (i.increments (H.dist i)).2.2

lemma Rates.velocities (H : Rates h N) :
    paired Test.scale (fun i : Test h N => i.z.V) (fun i => i.z'.V) := by
  have hc := heat_cost_pos h
  have hp := H.pos
  refine pair_of hc (fun i => ⟨H.win.speed i.n i.member,H.win.speed 0 i.member⟩)
    (D := cost B+heatCost B.b^2*H.K) (by positivity) ?_
  intro i
  have ht := (i.increments (H.dist i)).1
  rw [abs_sub_comm] at ht
  have hh := ((H.win.heat i.n i.member).remainders (H.win.heat 0 i.member)
    ip.rp.fc.fb.hL h.H.hb.1 (H.win.entrance i.member).1).2
  rw [norm_sub_rev,add_mul,mul_assoc]
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (sq_nonneg _)))

lemma Test.domain (i : Test h N) :
    SmoothGraph.base ip.rp.fc i.n i.z ∈ Inner.domain ip.rp.fc.fb.gp ∧
    SmoothGraph.base ip.rp.fc 0 i.z' ∈ Inner.domain ip.rp.fc.fb.gp :=
  ⟨(tangents h i.n i.member).domain,(tangents h 0 i.member).domain⟩

lemma Rates.inputs (H : Rates h N) :
    Inputs ip.rp.fc.fb.gp Test.scale (fun i : Test h N => meanAt ip i.n i.z)
      (fun i => meanAt ip 0 i.z') (fun i => i.z.v) (fun i => i.z'.v) := by
  refine ⟨pair_of (ip.rp.fc.hA_pos.trans_le (le_max_left _ ip.R_inc)) ?_ H.pos
    (fun i => (i.increments (H.dist i)).2.1),fun i => ?_,
      fun i => ?_,regular_of ?_⟩
  · intro i
    have hb (n : ℕ) : ‖SmoothGraph.base ip.rp.fc n (contact p n m i.x)‖ ≤
        max ip.rp.fc.A_c ip.R_inc := by
      have he := contact_equilibrium (input_red h.H n i.member)
      rw [Prod.norm_def,Real.norm_eq_abs]
      exact max_le_max he.coord.le he.slow.le
    exact ⟨hb i.n,hb 0⟩
  · have ht := quarter_bound (tangents h i.n i.member).domain
    exact ht
  · have ht := quarter_bound (tangents h 0 i.member).domain
    exact ht
  intro j
  obtain ⟨A,hA,ha⟩ := h.shapes j
  exact ⟨A,hA,fun i => (ha 0 i.x i.member).slow⟩

end FoldExit.Analytic
