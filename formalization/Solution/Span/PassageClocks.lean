module

public import Solution.Span.PassageScales

@[expose] public section

/-! # Pre-pole times and the two comparison segments -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Span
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
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}

def edge (ip : IncomingParams p) (z : Contact) (ε ρ : ℝ) :=
  fastTime z ε (pole ip 0 z-ρ)
def cutAt (z : Contact) (ε M : ℝ) := fastTime z ε (-M)

lemma cut_identity (z : Contact) (he : 0 < ε) (M : ℝ) :
    z.T-ε*cutAt z ε M = M*η ε^2 := by
  rw [cutAt,fastTime,mul_div_cancel₀ _ he.ne',slowTime]
  ring

lemma Fine.cut (P : Fine e g) (M : ℝ) (hτ : τ < z₀.T) :
    ∀ᶠ i in atTop, τ/e i ≤ cutAt z₀ (e i) M := by
  have hx : Tendsto (fun i => M*η (e i)^2) atTop (𝓝 (0:ℝ)) := by
    simpa using ((eta_at_zero.comp P.eps).pow 2).const_mul M
  filter_upwards [P.positive,hx.eventually (gt_mem_nhds (sub_pos.mpr hτ))] with i he hi
  rw [div_le_iff₀' he]
  linarith only [hi,cut_identity z₀ he M]

lemma compact_clocks (hx : x ∈ ball p B)
    (hM : 1 ≤ M) (hρ : ρ ∈ Ioc (0:ℝ) 1) (hA : 0 < A)
    (hf : compactSlopes ip B m ε M ρ A) (he : 0 < ε) :
    let z := contact p 0 m x
    let c := cutAt z ε M
    let t := edge ip z ε ρ
    c ≤ t ∧ η ε*(t-c) ≤ M+radius+A ∧
      ∀ u ∈ Icc c t, slopeAt ip (m.run 0 ε x) u ≤ (M+radius+A)*η ε := by
  intro z c t
  obtain ⟨hp,hb⟩ := hf x hx
  change pole ip 0 z ∈ Ioc 0 radius at hp
  have h₂ : -M ≤ pole ip 0 z-ρ := by linarith only [hp.1,hρ.2,hM]
  have h₄ := radius_pos
  have h₅ := zero_lt_one.trans_le hM
  refine ⟨(fastTime_monotone z he).monotone h₂,?_,?_⟩
  · dsimp only [t,c,edge,cutAt]
    rw [fast_span _ he]
    linarith only [hp.2,hρ.1,hA]
  intro u hu
  obtain ⟨s,hs,rfl⟩ := fast_interval z he h₂ hu
  exact (hb s hs).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (add_pos h₅ h₄).le) (eta_positive he).le)

def clocks (d : FactorsX B₀) (x : Input) (M K τ ρ ε σ : ℝ) :=
  let z := contact p 0 m x
  let c := cutAt z ε M
  let T := edge ip z ε ρ
  τ/ε ≤ c ∧ c ≤ T ∧ IncomingRange d z.T ε σ M ∧ Core d (m.run 0 ε x) K ε σ c T

lemma Fine.clocks (P : Fine e g) (J : Upper.Context h) (d : FactorsX B₀)
    (hx : x ∈ ball p B) (hτ : τ < (contact p 0 m x).T) (hρ : ρ ∈ Ioc (0:ℝ) 1) :
    ∃ M ≥ (1:ℝ), ∃ K > (0:ℝ), ∀ᶠ i in atTop, Span.clocks d x M K τ ρ (e i) (g i) := by
  let M := thresholdAt h a B₀.C
  have hm := threshold_ge h a B₀.C
  obtain ⟨A,hA,hf⟩ := compact_slopes J.box h.hh J.space J.op M hρ.1
  have hk := add_pos (add_pos (one_pos.trans_le hm) radius_pos) hA
  refine ⟨M,hm,M+radius+A,hk,?_⟩
  filter_upwards [P.eps.eventually hf,P.cut M hτ,P.range d le_rfl (contact p 0 m x).T,
    P.positive,P.unit,P.tests (d.core (M+radius+A))] with i hi h₁ h₂ he hu ht
  obtain ⟨hc,hb,hs⟩ := compact_clocks hx hm hρ hA hi he
  exact ⟨h₁,hc,h₂,hk.le,he,hu,h₂.initial,h₂.small,ht.1,ht.2,hb,hs⟩

end FoldExit.Span
