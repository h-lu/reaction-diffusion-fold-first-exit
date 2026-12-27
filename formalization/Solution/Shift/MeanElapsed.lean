module

public import Solution.Shift.VisitElapsed

@[expose] public section

/-! # Mean increments on the strip on either side of a given time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Shift
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}
open FoldExit.Phase
variable {hS : S ∈ Ioo τ (contact p 0 m x).T}
open FoldExit.RegularArc
variable {ρ' τ' : ℝ} {R₁ : Linearized W (down p x.2)}

structure Early (h : Setup ip B m E b θ I) (a ε : ℝ) (r : Run) (t : ℝ) : Prop
    extends Visit h a ε r t where
  short : ε*t ≤ B.b/2

def usual (B₀ : Bounds h a) (ε : ℝ) :=
  ReadyAt B₀ ε ∧ ε ≤ 1 ∧ ∀ {r t}, Visit h a ε r t → ε*t ≤ B.b/2 → RootField ip 0 (r.v t)

lemma usual_eventually (B₀ : Bounds h a) : ∀ᶠ ε in 𝓝[>] (0:ℝ), usual B₀ ε := by
  filter_upwards [B₀.eventually,Ioo_mem_nhdsGT one_pos,strip_root h a] with ε he hh hr
  exact ⟨he,hh.2.le,hr⟩

lemma mean_elapsed (he : usual B₀ ε) (P : Early h a ε r s) (Q : Early h a ε r t) :
    |avg (r.u t)-avg (r.u s)| ≤ stripRate h a*(ε*|t-s|) := by
  have hp := P.param.1
  let T := min (B.b/2/ε) r.t
  have hx : s ∈ Icc (a/ε) T :=
    ⟨(div_le_iff₀' hp).mpr P.late,le_min ((le_div_iff₀' hp).mpr P.short) P.clock.2⟩
  have hy : t ∈ Icc (a/ε) T :=
    ⟨(div_le_iff₀' hp).mpr Q.late,le_min ((le_div_iff₀' hp).mpr Q.short) Q.clock.2⟩
  have hi (y : ℝ) (hh : y ∈ Icc (a/ε) T) : Early h a ε r y :=
    ⟨⟨P.data,P.param,⟨(div_pos B₀.level.1 hp).le.trans hh.1,(le_min_iff.mp hh.2).2⟩,
      (div_le_iff₀' hp).mp hh.1⟩,(le_div_iff₀' hp).mp (le_min_iff.mp hh.2).1⟩
  have hc : ContinuousOn (fun y => avg (r.u y)) (Icc (a/ε) T) :=
    avgCLM.continuous.comp_continuousOn (visits_cont
      (fun y hh => (hi y hh).toVisit) (hx.1.trans hx.2)).1
  rw [← mul_assoc,← Real.norm_eq_abs]
  refine two_times hx hy (mul_nonneg (rate_pos h B₀.level.1).le hp.le) hc ?_
  intro y hh
  have H := hi y hh
  obtain ⟨Q⟩ := H.toVisit.motion he.1
  exact ⟨_,mean_fast Q.fast Q.lapU,mean_rate H.toVisit B₀.level.1 H.short
    (he.2.2 H.toVisit H.short)⟩

end FoldExit.Shift
