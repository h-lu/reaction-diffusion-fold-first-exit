module

public import Solution.Span.TailLimit

@[expose] public section

/-! # A common filter for convergence on shrinking final intervals -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Phase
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

abbrev Moment := ℕ × ℝ

def band (hs : τ < S) (e χ : ℕ → ℝ) : Filter Moment where
  sets := {U | ∃ t ∈ Ioo τ S, ∀ᶠ i in atTop, 0 < e i → ∀ y ∈ Icc (t/e i) (χ i), (i,y) ∈ U}
  univ_sets := by
    obtain ⟨u,hu⟩ := nonempty_Ioo.mpr hs
    exact ⟨u,hu,Eventually.of_forall fun _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro U V ⟨t,ht,hb⟩ hUV
    exact ⟨t,ht,hb.mono fun _ hi he y hy => hUV (hi he y hy)⟩
  inter_sets := by
    rintro U V ⟨s,ht,hb⟩ ⟨t,hu,hc⟩
    refine ⟨max s t,⟨lt_max_of_lt_left ht.1,max_lt ht.2 hu.2⟩,?_⟩
    filter_upwards [hb,hc] with i hi hj hx y hy
    exact ⟨hi hx y ⟨(div_le_div_of_nonneg_right (le_max_left _ _) hx.le).trans hy.1,hy.2⟩,
      hj hx y ⟨(div_le_div_of_nonneg_right (le_max_right _ _) hx.le).trans hy.1,hy.2⟩⟩

lemma eventually_band (hs : τ < S) (he : ∀ᶠ i in atTop, 0 < e i) {P : Moment → Prop} :
    (∀ᶠ x in band hs e χ, P x) ↔
      ∃ t ∈ Ioo τ S, ∀ᶠ i in atTop, ∀ y ∈ Icc (t/e i) (χ i), P (i,y) := by
  constructor
  · rintro ⟨t,ht,hb⟩
    exact ⟨t,ht,(hb.and he).mono fun _ hi => hi.1 hi.2⟩
  rintro ⟨t,ht,hb⟩
  exact ⟨t,ht,hb.mono fun _ hi _ => hi⟩

lemma band_index (hs : τ < S) (e χ : ℕ → ℝ) :
    Tendsto Prod.fst (band hs e χ) atTop := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hs
  intro U hU
  exact ⟨t,ht,(eventually_mem_set.mpr hU).mono fun _ hi _ _ _ => hi⟩

lemma band_interval (hs : τ < S) (ht : t ∈ Ioo τ S) (e χ : ℕ → ℝ) :
    ∀ᶠ u in band hs e χ, 0 < e u.1 ∧ u.2 ∈ Icc (t/e u.1) (χ u.1) :=
  ⟨t,ht,Eventually.of_forall fun _ hi _ hy => ⟨hi,hy⟩⟩

lemma band_time (hs : τ < S) (hi : Tendsto (fun i => e i*χ i) atTop (𝓝 S)) :
    Tendsto (fun x => e x.1*x.2) (band hs e χ) (𝓝 S) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    obtain ⟨t,h₁,h₂⟩ := exists_between (max_lt hs hb)
    filter_upwards [band_interval hs ⟨(le_max_left _ _).trans_lt h₁,h₂⟩ e χ] with x hx
    exact ((le_max_right _ _).trans_lt h₁).trans_le ((div_le_iff₀' hx.1).mp hx.2.1)
  intro b hb
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hs
  filter_upwards [band_interval hs ht e χ,(band_index hs e χ).eventually
    (hi.eventually (gt_mem_nhds hb))] with x hx hy
  exact (mul_le_mul_of_nonneg_left hx.2.2 hx.1.le).trans_lt hy

lemma terminal_iff (hs : τ < S) (he : ∀ᶠ i in atTop, 0 < e i) {F : ℕ → ℝ → X} :
    FinalControl S τ e χ F v ↔ Tendsto (fun x => F x.1 x.2) (band hs e χ) (𝓝 v) := by
  simp only [FinalControl,Metric.tendsto_nhds,eventually_band hs he,dist_eq_norm]

end FoldExit.Phase
