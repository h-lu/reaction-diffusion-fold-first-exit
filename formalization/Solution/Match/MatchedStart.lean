module

public import Solution.Match.ShortControl

@[expose] public section

/-! # Advance two solutions to their first common mean -/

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

structure Begun (p : Model) (B : Box) (ε δ Y L : ℝ) (q r : Run)
    (s t ρ c σ ζ T : ℝ) (o : ℝ → ℝ) (w : X) : Prop extends Link p B ε δ Y L q r s T o where
  leftStart : t+c*σ/ε ≤ T
  rightStart : t ≤ o T
  advance : ε*(o T-t) ≤ ζ*σ
  duration : η ε*(q.t-T) ≤ 2*ρ
  fast : ‖fastGap q r o T‖ ≤ ζ*σ/η ε
  slow : ‖slowGap q r o T-σ • w‖ ≤ ζ*σ
  timing : |timeGap ε o T-c*σ| ≤ ζ*σ

lemma advance_size (hY : 1 ≤ Y) (hζ : 0 < ζ) :
    ∃ K > (0:ℝ), 5*K ≤ ζ ∧ 16*K ≤ ζ ∧ 32*Y*K+K ≤ ζ ∧ K ≤ ζ := by
  have hy := one_pos.trans_le hY
  let K := ζ/(64*Y)
  have hk : 0 < K := by unfold K; positivity
  have h₁ : K*(64*Y) = ζ := div_mul_cancel₀ _ (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hY hk.le
  exact ⟨K,hk,by linarith only [h₁,h₂,hk],by linarith only [h₁,h₂,hk],
    by linarith only [h₁,h₂,hk],by linarith only [h₁,h₂,hk]⟩

lemma shifted_triangle (h₁ : ‖u-u₀‖ ≤ A) (h₂ : ‖u₀-v₀-w‖ ≤ C) (h₃ : ‖v-v₀‖ ≤ D) :
    ‖u-v-w‖ ≤ A+C+D := by
  rw [show u-v-w = (u-u₀)+(u₀-v₀-w)-(v-v₀) by abel]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

lemma advance_error (he : 0 < ε) (h₁ : t+c*σ/ε ≤ T) (h₂ : t ≤ T')
    (h₃ : ε*(T-(t+c*σ/ε)) ≤ ζ*σ) (h₄ : ε*(T'-t) ≤ ζ*σ) :
    |ε*(T-T')-c*σ| ≤ ζ*σ := by
  rw [mul_sub,mul_add,mul_div_cancel₀ _ he.ne'] at h₃
  have hh := mul_le_mul_of_nonneg_left h₁ he.le
  rw [mul_add,mul_div_cancel₀ _ he.ne'] at hh
  rw [abs_le]
  constructor
  · linarith only [hh,h₄]
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ he.le]

end FoldExit.Match
