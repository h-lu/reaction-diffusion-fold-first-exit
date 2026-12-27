module

public import Solution.Shift.MeanElapsed

@[expose] public section

/-! # Decay of the transverse part of a time increment -/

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

structure EarlyPair (h : Setup ip B m E b θ I) (a ε : ℝ) (r : Run) (δ s T : ℝ) : Prop where
  order : s ≤ T
  first : ∀ t ∈ Icc s T, Early h a ε r t
  second : ∀ t ∈ Icc s T, Early h a ε r (t+δ)

lemma EarlyPair.slab (P : EarlyPair h a ε r δ s T) :
    Slab h a ε r r δ s T :=
  ⟨P.order,fun _ ht => (P.first _ ht).toVisit,fun _ ht => (P.second _ ht).toVisit⟩

lemma decay_short (hl : 0 < p.L) (ha : 0 < a) (he : 0 < ε) (ht : a ≤ ε*(t-s)) :
    Span.decay p s t ≤ (μ p 1/2*a)⁻¹*ε := by
  have hp := half_pos (mu_pos hl one_pos)
  have hh := exponential_entry (sq_pos_of_pos hp) ha he ht
  rwa [Real.sqrt_sq hp.le] at hh

def crude (B₀ : Bounds h a) (L : ℝ) :=
  ∀ {r ε δ s T}, usual B₀ ε → EarlyPair h a ε r δ s T →
    Sustained p r r δ s T (L*|δ|) ∧
    ∀ t ∈ Icc s T, |ax r r δ t| ≤ L*(ε*|δ|) ∧ ‖vx r r δ t‖ ≤ L*(ε*|δ|)

lemma crude_exists (B₀ : Bounds h a) : ∃ L > (0:ℝ), crude B₀ L := by
  obtain ⟨K,hK,hb⟩ := increments h B₀.level 2
  let L := max K (stripRate h a)
  have h₁ : K ≤ L := le_max_left _ _
  have h₂ : stripRate h a ≤ L := le_max_right _ _
  refine ⟨L,hK.trans_le h₁,?_⟩
  intro r ε δ s T he P
  have h₃ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg δ)
  have h₄ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg P.slab.eps.le (abs_nonneg δ))
  have h₅ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg δ) he.2.1) hK.le
  have hu (t : ℝ) (ht : t ∈ Icc s T) :
      Sob p 2 (ux r r δ t) (K*|δ|) ∧ Sob p 2 (vx r r δ t) (K*(ε*|δ|)) := by
    have hi := hb (P.slab.first _ ht) (P.slab.second _ ht)
    rwa [add_sub_cancel_left] at hi
  have hs := hu s (left_mem_Icc.mpr P.order)
  refine ⟨⟨⟨hs.1.mono h₃,hs.2.mono (h₅.trans h₃)⟩,
    fun _ ht => ⟨(hu _ ht).1.norm.trans h₃,(hu _ ht).2.norm.trans (h₅.trans h₃)⟩⟩,?_⟩
  intro t ht
  have hh := mean_elapsed he (P.first _ ht) (P.second _ ht)
  rw [add_sub_cancel_left] at hh
  exact ⟨hh.trans (mul_le_mul_of_nonneg_right h₂ (mul_nonneg P.slab.eps.le (abs_nonneg δ))),
    (hu _ ht).2.norm.trans h₄⟩

end FoldExit.Shift
