module

public import Solution.Shift.StripGain

public section

/-! # Recovery of spatial derivatives after each positive slow interval -/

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

lemma restrict_slab (P : Slab h a ε r q δ s T) (ht : t ∈ Icc s T) :
    Slab h a ε r q δ t T :=
  ⟨ht.2,fun _ hx => P.first _ ⟨ht.1.trans hx.1,hx.2⟩,
    fun _ hx => P.second _ ⟨ht.1.trans hx.1,hx.2⟩⟩

lemma slab_gain (h : Setup ip B m E b θ I) (ha : a ∈ Ioc (0:ℝ) 1) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ {r q ε δ s T A}, ε ≤ 1 → Slab h a ε r q δ s T →
      (∀ t ∈ Icc s T, Fields p j (ux r q δ t) (vx r q δ t) A) →
      ∀ t ∈ Icc s T, a ≤ ε*(t-s) → Fields p (j+1) (ux r q δ t) (vx r q δ t) (K*A) := by
  obtain ⟨L,hL,hb⟩ := field_pair h ha j
  obtain ⟨K,hK⟩ := gain_exists
  have := hK.1
  have := ha.1
  refine ⟨K*(diffusionFactor a+3*L),by unfold diffusionFactor; positivity,?_⟩
  intro r q ε δ s T A he P hh t ht h₀
  have h₁ (u : ℝ) (hu : u ∈ Icc s T) :
      Fields p j (fx p ε r q δ u) (gx p ε r q δ u) (L*A) :=
    hb (P.first _ hu) (P.second _ hu) (hh _ hu)
  obtain ⟨hu,hv,hf,hg⟩ := P.mild
  have h₂ := mul_nonneg hL.le (hh _ ht).fast.nn
  rw [mul_assoc,add_mul,mul_assoc 3]
  refine ⟨delayed_gain hK P.eps he ht.2 ha h₀ h₂ hu hf (fun _ hy =>
      ⟨(hh _ hy).fast,by rw [one_mul]; exact (h₁ _ hy).fast⟩),
    delayed_gain hK P.eps le_rfl ht.2 ha h₀ h₂ hv hg (fun _ hy => ⟨(hh _ hy).slow,?_⟩)⟩
  simpa only [abs_of_pos P.eps] using sob_smul (h₁ _ hy).slow ε

theorem early_smoothing (B₀ : Bounds h a) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ {r ε δ s T}, usual B₀ ε → EarlyPair h a ε r δ s T →
      ∀ t ∈ Icc s T, (j+1:ℝ)*a ≤ ε*(t-s) →
        Fields p j (ux r r δ t) (vx r r δ t) (C*(ε*|δ|)) := by
  induction j with
  | zero => simpa using strip_gain B₀
  | succ j ih =>
    obtain ⟨C,hC,hb⟩ := ih
    obtain ⟨K,hK,hg⟩ := slab_gain h B₀.level j
    refine ⟨K*C,mul_pos hK hC,?_⟩
    intro r ε δ s T he P t ht hh
    rw [Nat.cast_succ] at hh
    have hp := P.slab.eps
    let z := t-a/ε
    have hz : ε*(t-z) = a := by unfold z; rw [sub_sub_cancel,mul_div_cancel₀ _ hp.ne']
    have h₁ : (j+1:ℝ)*a ≤ ε*(z-s) := by linarith only [hz,hh]
    have h₂ : s ≤ z := sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((mul_nonneg (by positivity) B₀.level.1.le).trans h₁) hp)
    have h₃ : z ≤ t := sub_le_self _ (div_nonneg B₀.level.1.le hp.le)
    have hs := restrict_slab P.slab ⟨h₂,h₃.trans ht.2⟩
    rw [mul_assoc]
    refine hg he.2.1 hs ?_ t ⟨h₃,ht.2⟩ hz.ge
    intro y hy
    exact hb he P _ ⟨h₂.trans hy.1,hy.2⟩
      (h₁.trans (mul_le_mul_of_nonneg_left (sub_le_sub hy.1 (le_refl s)) hp.le))

end FoldExit.Shift
