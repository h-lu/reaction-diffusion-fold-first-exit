module

public import Solution.Match.ErrorDynamics

@[expose] public section

/-! # An additive envelope for a short terminal interval -/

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

def persistent (b₁ K A : ℝ) := K*(1+A)/b₁
def speedCost (b₁ K A : ℝ) := K*(persistent b₁ K A+1+A)+1
def burstCost (b₁ K : ℝ) := 2+K/b₁

def envelope (b₁ K A ζ ε σ s t : ℝ) :=
  2*ζ*σ + K*ζ/b₁*σ*(1-Real.exp (-b₁*(t-s))) +
    speedCost b₁ K A*σ*(η ε*(t-s))

lemma speed_pos (hb : 0 < b₁) (hK : 0 < K) (hA : 0 < A) : 0 < speedCost b₁ K A := by
  unfold speedCost persistent
  positivity

structure Margin (b₁ K A ζ ε σ γ ρ : ℝ) : Prop where
  rate : 0 < b₁
  lip : 0 < K
  cost : 0 < A
  small : 0 < ζ
  eps : 0 < ε
  mass : 0 < σ
  unit : γ ≤ 1
  burst : burstCost b₁ K*ζ ≤ γ/2
  late : speedCost b₁ K A*(2*ρ) ≤ γ/2

lemma envelope_init (b₁ K A ζ ε σ s : ℝ) : envelope b₁ K A ζ ε σ s s = 2*ζ*σ := by
  simp [envelope]

lemma Margin.bounds (P : Margin b₁ K A ζ ε σ γ ρ) (hs : s ≤ t)
    (ht : η ε*(t-s) ≤ 2*ρ) :
    0 < envelope b₁ K A ζ ε σ s t ∧ envelope b₁ K A ζ ε σ s t ≤ γ*σ := by
  have hb := P.rate
  have hK := P.lip
  have hz := P.small
  have hp := P.mass
  have hd := sub_nonneg.mpr hs
  have hc := speed_pos hb hK P.cost
  have he := eta_positive P.eps
  have h₁ := (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hd))
  have h₂ := Real.exp_pos (-b₁*(t-s))
  unfold envelope
  refine ⟨by have := sub_nonneg.mpr h₁; positivity,?_⟩
  have h₃ := mul_le_of_le_one_right (by positivity : 0 ≤ K*ζ/b₁*σ)
    (sub_le_self (1:ℝ) h₂.le)
  have h₄ := mul_le_mul_of_nonneg_left ht (mul_pos hc hp).le
  have h₅ := mul_le_mul_of_nonneg_right P.burst hp.le
  unfold burstCost at h₅
  rw [mul_div_right_comm] at h₃ ⊢
  linarith only [h₃,h₄,h₅,mul_le_mul_of_nonneg_right P.late hp.le]

lemma Margin.derivative (P : Margin b₁ K A ζ ε σ γ ρ) (s t : ℝ) :
    HasDerivAt (envelope b₁ K A ζ ε σ s)
      (K*ζ*σ*Real.exp (-b₁*(t-s))+speedCost b₁ K A*σ*η ε) t := by
  have hd := ((((hasDerivAt_id' t).sub_const s).const_mul (-b₁)).exp.const_sub 1).const_mul
    (K*ζ/b₁*σ)
  have he := (((hasDerivAt_id' t).sub_const s).const_mul (η ε)).const_mul
    (speedCost b₁ K A*σ)
  refine ((hd.const_add (2*ζ*σ)).add he).congr_deriv ?_
  have := P.rate.ne'
  field_simp

end FoldExit.Match
