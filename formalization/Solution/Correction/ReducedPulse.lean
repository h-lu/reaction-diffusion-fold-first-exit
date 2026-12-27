module

public import Solution.Correction.PulseMass

@[expose] public section

/-! # The omitted part of the reduced path near the entrance -/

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

abbrev slowPath (p : Model) (m : Family) (n : ℕ) (x : Input) := (contact p n m x).path
abbrev fastPath (ip : IncomingParams p) (m : Family) (n : ℕ) (x : Input) :=
  redFast ip n (contact p n m x)
abbrev redForce (ip : IncomingParams p) (m : Family) (n : ℕ) (x : Input) (t : ℝ) :=
  slowAt ip n (slowPath p m n x t)

lemma Patch.stop (H : Patch h) (n : ℕ) (hx : x ∈ ball p B) :
    H.d < (contact p n m x).T := by
  linarith only [H.time,(input_red h.H n hx).lo,h.H.hb.1]

lemma Patch.one (H : Patch h) (hx : x ∈ ball p B) : H.d ≤ 1 :=
  (H.stop 0 hx).le.trans
    (h.H.entry 0 x hx (E/2) ⟨half_pos h.H.hE,half_lt_self h.H.hE⟩).time

lemma Patch.equation (H : Patch h) (n : ℕ) (hx : x ∈ ball p B) :
    mild p n 1 0 (Icc 0 H.d) (datum p n x) (redForce ip m n x) (slowPath p m n x) :=
  mild_mono (input_red h.H n hx).red.2.1 (Icc_subset_Icc_right (H.stop n hx).le)

lemma Patch.stationary_data (H : Patch h) (n : ℕ) (hx : x ∈ ball p B)
    (ht : t ∈ Icc 0 H.d) :
    let u := fastPath ip m n x t
    proj n u = u ∧ lap p u (-F p n 0 u (slowPath p m n x t)) := by
  have hc := h.H.charts n
  rw [h.H.graph] at hc
  exact lower_equilibrium hc ((input_red h.H n hx).red.2.2.1 t ⟨ht.1,ht.2.trans (H.stop n hx).le⟩)

lemma Patch.slow_tail (H : Patch h) :
    ∃ A > (0:ℝ), ∃ C > (0:ℝ), ∀ {n : ℕ}, Leakage.Large p n →
      ∀ x ∈ ball p B, tiny p B.b H.d x → ∀ t ∈ Icc 0 H.d,
        ‖lower p (order p) (high n (slowPath p m 0 x t))‖ ≤ scale p n*(pulse p n t*A+C) := by
  obtain ⟨L,hL,hl⟩ := h.W.region.source (order p)
  let A := fieldBound p B H.δ
  have ha : 0 < A := H.bound_pos
  let C := L*(1+A)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨A,ha,2*C,by positivity,?_⟩
  intro n hn x hx hy t ht
  have hm := H.equation 0 hx
  have hb (s : ℝ) (hs : s ∈ Icc 0 t) : Sob p (order p) (high n (redForce ip m 0 x s)) (1*C) := by
    have hz := H.reduced_zone 0 hx hy (Icc_subset_Icc_right ht.2 hs)
    rw [one_mul]
    exact high_bound (hl 0 hz.range.small hz.range.fast hz.range.slow hz.fields).slow n
  have hh := high_mild ip.rp.fc.fb.hL (show 0 < n by have := hn.two; omega)
    one_pos ht.1 hc.le (mild_mono hm (Icc_subset_Icc_right ht.2))
      (high_bound (H.static_zone 0 hx hy).fields.slow n) hb
  rw [sub_zero,one_mul] at hh
  exact heat_pulse h.hh hn hc.le hh

end FoldExit.Correction
