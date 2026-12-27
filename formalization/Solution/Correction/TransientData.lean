module

public import Solution.Correction.WeakDecay

@[expose] public section

/-! # Frozen displacement equations around the actual projected equilibria -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
variable {H : Patch h}

def offset (p : Model) (m : Family) (n : ℕ) (x : Input) (Z : ℝ → X) (t : ℝ) :=
  Z t-equilibrium p m n x

def increment (p : Model) (φ : Reaction) (m : Family) (n : ℕ) (x : Input) (Z : ℝ → X) (t : ℝ) :=
  react p φ 0 (Z t) (datum p n x)-react p φ 0 (equilibrium p m n x) (datum p n x)

def forcing (p : Model) (m : Family) (n : ℕ) (x : Input) (Z : ℝ → X) (t : ℝ) :=
  F p n 0 (Z t) (datum p n x)-F p n 0 (equilibrium p m n x) (datum p n x)

structure Transient (H : Patch h) (n : ℕ) (x : Input) (Z : ℝ → X) : Prop where
  member : x ∈ ball p B
  near : tiny p B.b H.d x
  path : frozenAt p m n x Z

lemma static_data (h : Setup ip B m E b θ I) (n : ℕ) (hx : x ∈ ball p B) :
    let u := equilibrium p m n x
    proj n u = u ∧ lap p u (-F p n 0 u (datum p n x)) := by
  have hr := input_red h.H n hx
  have ht := hr.red.2.2.1 0 (left_mem_Icc.mpr hr.red.1.le)
  rw [hr.red.2.1.1,← h.H.graph] at ht
  exact lower_equilibrium (h.H.charts n) ht

lemma Transient.equation (ht : Transient H n x Z) (hT : 0 ≤ T) :
    mild p n 1 0 (Icc 0 T) (offset p m n x Z 0) (forcing p m n x Z) (offset p m n x Z) := by
  obtain ⟨hp,hl⟩ := static_data h n ht.member
  have hz := ht.path.1
  rw [offset,hz.1]
  exact Incoming.mild_sub (mild_mono hz Icc_subset_Ici_self) (stationary hp hl hT)

lemma Transient.continuous (ht : Transient H n x Z) :
    ContinuousOn (forcing p m n x Z) (Icc 0 T) := by
  apply ContinuousOn.sub _ continuousOn_const
  intro t hs
  have hc := (contDiffAt_F ip.rp.fc.fb.hL n (ht.path.2.1 _ hs.1)).continuousAt
  exact hc.comp_continuousWithinAt (f := fun s => ((0:ℝ),Z s,datum p n x))
    (continuousWithinAt_const.prodMk
      (((ht.path.1.2.1.mono Icc_subset_Ici_self) _ hs).prodMk continuousWithinAt_const))

lemma forcing_eq (p : Model) (m : Family) (n : ℕ) (x : Input) (Z : ℝ → X) (t : ℝ) :
    forcing p m n x Z t = proj n (increment p p.f m n x Z t) := by
  rw [increment,← projCLM_eq_proj,map_sub,projCLM_eq_proj,projCLM_eq_proj]
  rfl

lemma trace_eq (p : Model) (m : Family) (n : ℕ) (x : Input) (Z : ℝ → X) (t : ℝ) :
    memoryTrace p n (m.graph n) x Z t = proj n (Q (increment p p.g m n x Z t)) := by
  rw [increment,← QCLM_eq_Q,map_sub,QCLM_eq_Q,QCLM_eq_Q,← projCLM_eq_proj,map_sub,
    projCLM_eq_proj,projCLM_eq_proj,memoryTrace]
  dsimp only [slow,G]
  rw [add_sub_add_left_eq_sub]
  rfl

end FoldExit.Correction
