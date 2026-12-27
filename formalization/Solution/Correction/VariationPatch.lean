module

public import Solution.Correction.SlowDerivativePair

@[expose] public section

/-! # The continuous first variation on a common initial interval -/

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
variable {P' : ℝ → X}

structure Variation (H : Patch h) (n : ℕ) (x : Input) (Z P : ℝ → X) (w : X) : Prop where
  member : x ∈ ball p B
  near : tiny p B.b H.d x
  data : FirstCorrection ip m n x Z P w

abbrev drive (ip : IncomingParams p) (m : Family) (n : ℕ) (x : Input) (P : ℝ → X) :=
  variationSource ip n (contact p n m x) P

lemma Variation.atTime (r : Variation H n x Z P w) (ht : t ∈ Icc 0 H.d) :
    OnPatch H n x t := ⟨r.member,r.near,ht⟩

lemma Variation.frozen (r : Variation H n x Z P w) :
    Transient H n x Z := ⟨r.member,r.near,r.data.frozenPath⟩

lemma Variation.equation (r : Variation H n x Z P w) :
    mild p n 1 0 (Icc 0 H.d) (memoryValue p n (m.graph n) x Z) (drive ip m n x P) P :=
  mild_mono r.data.equation (fun _ ht => ⟨ht.1,ht.2.trans_lt (H.stop n r.member)⟩)

lemma Variation.projected (r : Variation H n x Z P w) (ht : t ∈ Icc 0 H.d) :
    proj n (P t) = P t := (r.equation.2.2 t ht).1

lemma Patch.continuous_source (H : Patch h) (n : ℕ) (hx : x ∈ ball p B) :
    ContinuousOn (sourceAt ip m n x) (Icc 0 H.d) := by
  have hc := h.H.charts n
  rw [h.H.graph] at hc
  exact ((input_red h.H n hx).source_continuous hc).mono
    (fun _ ht => ⟨ht.1,ht.2.trans_lt (H.stop n hx)⟩)

lemma Variation.continuous (r : Variation H n x Z P w) :
    ContinuousOn (drive ip m n x P) (Icc 0 H.d) := by
  have hc := h.H.charts n
  rw [h.H.graph] at hc
  have ha : ContinuousOn (driftAt ip m n x) (Icc 0 H.d) := by
    intro t ht
    have hr := H.root n r.member ht
    have hd := slow_twice ip.rp.fc.fb.hL hc hr.lower hr.positive
    exact (hd.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuousAt.comp_continuousWithinAt
      ((H.equation n r.member).2.1 t ht)
  exact (ha.clm_apply r.equation.2.1).add (H.continuous_source n r.member)

lemma at_start (hp : 0 < T) (hu : ContinuousOn U (Icc 0 T)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (hb : ∀ t ∈ Ioc 0 T, Sob p k (U t) (g t))
    (ht : t ∈ Icc 0 T) : Sob p k (U t) (g t) := by
  rcases ht.1.eq_or_lt with rfl|ht'
  · have hs : Icc (0:ℝ) T ∈ 𝓝[>] 0 := mem_of_superset (Ioo_mem_nhdsGT hp) Ioo_subset_Icc_self
    exact sob_limit ((hu _ ht).mono_left (nhdsWithin_le_of_mem hs))
      ((hg _ ht).mono_left (nhdsWithin_le_of_mem hs))
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hp)).mono fun t ht => hb t (Ioo_subset_Ioc_self ht))
  exact hb _ ⟨ht',ht.2⟩

lemma Patch.closed_source (H : Patch h) :
    ∃ C > (0:ℝ), ∀ {n x t}, OnPatch H n x t → Sob p (order p) (sourceAt ip m n x t) C := by
  obtain ⟨C,hc,hs⟩ := H.source_bound
  refine ⟨C,hc,?_⟩
  intro n x t a
  exact at_start H.pos (H.continuous_source n a.member) continuousOn_const
    (fun s hs' => hs ⟨a.member,a.near,Ioc_subset_Icc_self hs'⟩ hs'.1) a.time

end FoldExit.Correction
