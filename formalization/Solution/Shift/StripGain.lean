module

public import Solution.Shift.StripMemory

public section

/-! # Relaxation and interior smoothing of field differences -/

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

lemma strip_gain (B₀ : Bounds h a) :
    ∃ C > (0:ℝ), ∀ {r ε δ s T}, usual B₀ ε → EarlyPair h a ε r δ s T →
      ∀ t ∈ Icc s T, a ≤ ε*(t-s) → Fields p 0 (ux r r δ t) (vx r r δ t) (C*(ε*|δ|)) := by
  obtain ⟨L,hL,hb⟩ := crude_exists B₀
  let D := (μ p 1/2*a)⁻¹
  have hp := mu_pos ip.rp.fc.fb.hL one_pos
  have hD : 0 < D := inv_pos.mpr (mul_pos (half_pos hp) B₀.level.1)
  have := one_pos.trans_le B₀.surface.one
  have := B₀.gain_pos
  let C := (D*(1+B₀.K)+B₀.gain+B₀.K)*L
  refine ⟨max C L,hL.trans_le (le_max_right _ _),?_⟩
  intro r ε δ s T he P t ht hy
  obtain ⟨H,hc⟩ := hb he P
  have h₁ := P.slab.reconstruct he.1 ht (hc t ht).1 (hc t ht).2
  have h₂ := P.slab.decay he.1 H ht
  have h₃ := mul_le_mul (decay_short ip.rp.fc.fb.hL B₀.level.1 P.slab.eps hy)
    (P.slab.initial he.1 H.1) (norm_nonneg _) (mul_pos hD P.slab.eps).le
  have hn := mul_nonneg P.slab.eps.le (abs_nonneg δ)
  refine ⟨sob_zero.mpr (h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hn))),sob_zero.mpr ((hc t ht).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hn))⟩
  refine (add_le_add (h₂.trans (add_le_add h₃ le_rfl)) le_rfl).trans_eq ?_
  unfold C D
  ring

lemma delayed_gain (hK : Gain K) (he : 0 < ε) (hd : ε ≤ D)
    (ht : t ≤ T) (hτ : a ∈ Ioc (0:ℝ) 1) (hh : a ≤ ε*(t-s)) (hm : 0 ≤ M)
    (hu : mild p 0 D s (Icc s T) w f U) (hf : ContinuousOn f (Icc s T))
    (hb : ∀ x ∈ Icc s T, Sob p j (U x) A ∧ Sob p j (f x) (D*M)) :
    Sob p (j+1) (U t) (K*(diffusionFactor a*A + 3*M)) := by
  obtain ⟨z,hz,hzt,heq,hsub⟩ := short_interval he hd ht hτ.1 hh
  have hd' := he.trans_le hd
  have h₁ := mild_restrict_right hd'.le hz.1 hzt.le (mild_mono hu (Icc_subset_Icc_right ht))
  have hy := hK.2 hd' hzt (heq.le.trans hτ.2) hm h₁ (hf.mono hsub)
    (fun _ hx => (hb _ (hsub hx)).2) (hb _ (hsub (left_mem_Icc.mpr hzt.le))).1
  rwa [heq] at hy

end FoldExit.Shift
