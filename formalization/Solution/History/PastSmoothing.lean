module

public import Solution.History.HistoryOperator

@[expose] public section

/-! # A unit of heat smoothing with arbitrary starting time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.History
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ} {rank : ι → ℕ}
open FoldExit.ExitData FoldExit.AiryPole
open FoldExit.PoleData
variable {D₁ D₂ : ℝ → ℝ}
variable {J : Quadrature.Bounds d₀}
variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {f₁ f₂ : ℝ → W₀}
open FoldExit.Quadrature
variable {o : ℝ → ℝ} {Z₀ : ℝ → ℝ → X} {z₀ : Test d₀}
open FoldExit.Outgoing
variable {D₀' : Tracks d₀ f}
variable (D : Tracks d₀ f)

lemma gain_past (hl : Gain L) (ht : t ∈ Icc s 0) (hm : 0 ≤ M)
    (hu : mild p n 1 s (Icc s 0) w V U) (hf : ContinuousOn V (Icc s 0))
    (hb : ∀ x ∈ Icc s 0, Sob p j (V x) M) (hw : Sob p (j+1) w A)
    (hc : ∀ x ∈ Icc s 0, Sob p j (U x) C) :
    Sob p (j+1) (U t) (A + L*(2*C + 3*M)) := by
  have hL := hl.1
  have hC := (hc t ht).nn
  have hs : Icc s t ⊆ Icc s 0 := Icc_subset_Icc_right ht.2
  have hh := mild_mono hu hs
  by_cases hst : t-s ≤ 1
  · have hv := hl.from_initial one_pos ht.1 (by rwa [one_mul]) hm hh (hf.mono hs)
      (fun x hx => by rw [one_mul]; exact hb x (hs hx)) hw
    exact hv.mono (add_le_add_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) hL.le) _)
  have ha : s ≤ t-1 := by linarith
  have ht₁ : t-1 < t := sub_lt_self _ one_pos
  have hr : Icc (t-1) t ⊆ Icc s 0 := Icc_subset_Icc ha ht.2
  have hv := hl.2 one_pos ht₁ (by rw [sub_sub_cancel,one_mul]) hm
    (mild_restrict_right zero_le_one ha ht₁.le hh)
    (hf.mono hr) (fun x hx => by rw [one_mul]; exact hb x (hr hx))
    (hc (t-1) ⟨ha,ht₁.le.trans ht.2⟩)
  rw [sub_sub_cancel,one_mul,diffusionFactor,Real.one_rpow,show (1:ℝ)+1=2 by norm_num] at hv
  exact hv.mono (le_add_of_nonneg_left hw.nn)

structure Pulse (d₀ : RangeData h) extends Past d₀ where
  start : ℝ
  before : start ≤ t

lemma Pulse.valid (i : Pulse d₀) : i.t ∈ Icc i.start 0 := ⟨i.before,i.nonpos⟩
lemma Pulse.initial (i : Pulse d₀) : i.start ≤ 0 := i.before.trans i.nonpos
abbrev Pulse.origin (i : Pulse d₀) : Past d₀ := ⟨i.z,i.start,i.initial⟩

abbrev emitted (i : Pulse d₀) := D.impulse i.z 0 i.start i.t

lemma pulse_decay (i : Pulse d₀) :
    ‖emitted D i‖ ≤ Real.exp (-(μ p 1/2)*(i.t-i.start))*‖D.force i.z 0 i.start‖ :=
  (D.flow i.z 0).decay (D.zero i.z 0 i.initial) (D.evolves i.z 0 _ i.initial) i.valid

lemma emitted_regular (J : Bounds d₀) : regularFamily p (emitted D) := by
  have hv := (force_pair D J).full
  obtain ⟨L,hL⟩ := gain_exists
  have hl := hL.1
  intro j
  induction j with
  | zero =>
    obtain ⟨A,hA,ha⟩ := hv 0
    refine ⟨A,hA,fun i => sob_zero.mpr ((pulse_decay D i).trans ?_)⟩
    have hg := (D.flow i.z 0).gap
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hg).le)
        (sub_nonneg.mpr i.before)))).trans (ha i.origin).norm
  | succ j ih =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨A,hA,ha⟩ := hv (j+1)
    obtain ⟨M,hM,hm⟩ := op_regular D J j
    refine ⟨A+L*(2*C+3*(M*C)),hA.trans (le_add_of_nonneg_right (by positivity)),?_⟩
    intro i
    have hu : Evolves p 0 (D.op i.z 0) i.start (D.force i.z 0 i.start) (D.impulse i.z 0 i.start) :=
      D.evolves i.z 0 _ i.initial
    refine gain_past hL i.valid (by positivity) hu
      (((D.flow i.z 0).continuous.mono Icc_subset_Iic_self).clm_apply hu.cont)
      ?_ (ha i.origin) ?_
    · intro x hx
      exact hm ⟨i.z,x,hx.2⟩ (hc ⟨⟨i.z,x,hx.2⟩,i.start,hx.1⟩)
    intro x hx
    exact hc ⟨⟨i.z,x,hx.2⟩,i.start,hx.1⟩

end FoldExit.History
