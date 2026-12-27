module

public import Solution.Restart.MatchedForces

public section

/-! # A common monotone interval with constants independent of the matching time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Restart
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
variable {ys : ℕ → Input}
open FoldExit.Shift
open FoldExit.Alignment
variable {o : ℝ → ℝ} {s' t' T' D' A' : ℝ}

lemma arc_family (J : Upper.Context h) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∃ Y ≥ (1:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ x ∈ ball p B, ∀ t, ε ∈ Ioo 0 E → θ/ε ≤ fastTime (contact p 0 m x) ε t →
        pole ip 0 (contact p 0 m x)-t ∈ Icc (δ/2) (2*δ) →
        Arc p B 0 ε (m.run 0 ε x) (fastTime (contact p 0 m x) ε t) δ Y := by
  obtain ⟨δ,hδ,hr⟩ := uniform_ramps J.box h.hh J.space J.op
  obtain ⟨Y,hY,hm⟩ := motions h J.op
  refine ⟨δ,hδ,Y,hY,?_⟩
  filter_upwards [hr,hm] with ε hi hj x hx t he ht hh
  have ha := hi 0 x hx t hh
  have hf := (h.H.entry 0 x hx ε he).stopped.mild le_rfl
  have h₁ := (div_pos h.width.pos he.1).le.trans ht
  exact ⟨ha,he.1,hY,hf.1.2.1.mono (Icc_subset_Icc_left h₁),
    hf.2.2.1.mono (Icc_subset_Icc_left h₁),hj he 0 x hx _ ht _ ha⟩

lemma phase_near (P : Seed h x ys τ e g v) (hw : B.δ < W.radius) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, pole ip 0 (contact p 0 m (ys i)) -
      changePhase (contact p 0 m (ys i)) (contact p 0 m x) (e i)
        (pole ip 0 (contact p 0 m x)-δ) ∈ Icc (δ/2) (2*δ) := by
  have hh := (contact_pole P hw).sub
    ((contact_ratio P hw).const_sub (pole ip 0 (contact p 0 m x)-δ))
  rw [sub_zero,sub_sub_cancel] at hh
  exact hh.eventually (Icc_mem_nhds (half_lt_self hδ) (by linarith only [hδ]))

lemma twins (J : Upper.Context h) (P : Seed h x ys τ e g v) (hw : B.δ < W.radius) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∃ Y ≥ (1:ℝ), ∃ L ≥ (1:ℝ), ∀ᶠ i in atTop,
      Twin p B (e i) δ Y L (Shift.perturbed m ys e i) (reference m x e i)
        (last ip m x e δ i) := by
  obtain ⟨δ,hδ,Y,hY,ha⟩ := arc_family J
  obtain ⟨L,hL,h₀,hf⟩ := force_exists J
  refine ⟨δ,hδ,Y,hY,L,hL,?_⟩
  have ht : θ < (contact p 0 m x).T := (h.first P.base 0).trans_le (min_le_left _ _)
  filter_upwards [P.fine.eps.eventually ha,P.fine.eps.eventually hf,P.fine.unit,P.live,
    phase_near P hw hδ.1,(slow_edge P.fine ip (contact p 0 m x) δ).eventually
      (lt_mem_nhds ht)] with i hi hj hu hl hh ht'
  have he := hl.2.1
  have hs := (div_le_iff₀' he.1).mpr ht'.le
  have hx := hi x P.base _ he hs (by
    rw [sub_sub_cancel]
    exact ⟨(half_lt_self hδ.1).le,by linarith only [hδ.1]⟩)
  have hy := hi _ hl.1 _ he (by rw [phase_eq _ _ he.1]; exact hs) hh
  rw [phase_eq _ _ he.1] at hy
  exact ⟨hy,hx,hL,h₀,hj P.base hl.1 he hs,hu⟩

end FoldExit.Restart
