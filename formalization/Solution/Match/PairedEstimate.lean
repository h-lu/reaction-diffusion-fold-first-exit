module

public import Solution.Match.BeginPair

@[expose] public section

/-! # Endpoint and history estimates with the physical exit clocks -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Match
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
open FoldExit.Restart
variable {y₁ y₂ G₁ G₂ V₁ V₂ : X} {Z₁ : ℝ → ℝ} {ζ κ₁ : ℝ}
variable {b₁ d₁ : ℝ}

structure Close (p : Model) (B : Box) (ε δ Y L : ℝ) (q r : Run)
    (s t c σ γ T : ℝ) (o : ℝ → ℝ) (v : X) : Prop extends Link p B ε δ Y L q r s T o where
  leftStart : t+c*σ/ε ≤ T
  rightStart : t ≤ o T
  advance : ε*(o T-t) ≤ γ*σ
  fast : ∀ y ∈ Icc T q.t, ε*‖fastGap q r o y‖ ≤ γ*σ
  slow : ∀ y ∈ Icc T q.t, ε*‖slowGap q r o y‖ ≤ γ*σ
  timing : ∀ y ∈ Icc T q.t, |timeGap ε o y-c*σ| ≤ γ*σ
  outcome : ‖q.v q.t-r.v r.t-σ • v‖ ≤ 2*γ*σ

lemma Begun.close (P : Begun p B ε δ Y L q r s t ρ c σ ζ T o w)
    (hl : 0 < p.L) (hw : lap p w z) (hv : ‖v-w‖ ≤ γ)
    (hm : Margin (μ p 1/2) (energyCost L Y) (budget w z) ζ ε σ γ ρ)
    (hz : ζ ≤ γ)
    (hu : ε*(ζ/η ε+persistent (μ p 1/2) (energyCost L Y) (budget w z)) ≤ γ)
    (hb : ε*(γ+‖w‖) ≤ γ) :
    Close p B ε δ Y L q r s t c σ γ T o v := by
  have H := P.toLink.system hm.mass hw c
  have hd {x} (hx : x ∈ Icc T q.t) :=
    short_control hm H hl P.fast P.slow P.timing P.duration hx
  have he := hm.eps.le
  have hs := hm.mass.le
  refine ⟨P.toLink,P.leftStart,P.rightStart,P.advance.trans (mul_le_mul_of_nonneg_right hz hs),
    ?_,?_,fun _ hx => (hd hx).2.2,?_⟩
  · intro x hx
    refine (mul_le_mul_of_nonneg_left (hd hx).1 he).trans ?_
    rw [mul_div_right_comm ζ,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu hs
  · intro x hx
    have hi := (norm_sub_le_norm_sub_add_norm_sub (slowGap q r o x) (σ • w) 0).trans
      (add_le_add (hd hx).2.1 le_rfl)
    rw [sub_zero,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hm.mass,mul_comm σ,← add_mul] at hi
    exact (mul_le_mul_of_nonneg_left hi he).trans ((mul_assoc _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right hb hs))
  have hi := (hd (right_mem_Icc.mpr P.start.2)).2.1
  rw [slowGap,P.clock.last] at hi
  refine (norm_sub_le_norm_sub_add_norm_sub _ (σ • w) _).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hm.mass,norm_sub_rev w]
  linarith only [hi,mul_le_mul_of_nonneg_left hv hs]

lemma Close.time (P : Close p B ε δ Y L q r s t c σ γ T o v) :
    |ε*(q.t-r.t)-c*σ| ≤ γ*σ := by
  have hi := P.timing _ (right_mem_Icc.mpr P.start.2)
  rwa [timeGap,P.clock.last] at hi

end FoldExit.Match
