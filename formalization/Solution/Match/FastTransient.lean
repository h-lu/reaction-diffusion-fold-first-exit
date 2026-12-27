module

public import Solution.Match.SmallEnvelope

public section

/-! # Uniform fast decay up to the first contact with the envelope -/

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

lemma fast_transient (P : Margin (μ p 1/2) K A ζ ε σ γ ρ)
    (H : Dynamics p ε (A*σ) K s T U V Z₁) (hl : 0 < p.L)
    (hu : ‖U s‖ ≤ ζ*σ/η ε) (ht : t ∈ Icc s T)
    (hv : ∀ x ∈ Icc s t, ‖V x‖ ≤ σ) :
    ‖U t‖ ≤ Real.exp (-(μ p 1/2)*(t-s))*(ζ*σ/η ε) + persistent (μ p 1/2) K A*σ := by
  have hK := P.lip
  have ha := P.cost
  have hσ := P.mass
  have hh := normal_decay (w := 0) hl ht.1 (d := K*(σ+A*σ))
    (by positivity) (H.fastCont.mono (Icc_subset_Icc_right ht.2))
  simp only [sub_zero] at hh
  refine (hh ?_).trans (add_le_add (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)
    (le_of_eq (by unfold persistent; ring)))
  intro x hx
  obtain ⟨v,hd,hb⟩ := H.fast x ⟨hx.1,hx.2.trans ht.2⟩
  exact ⟨v,hd,hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (hv _ (Ioc_subset_Icc_self hx)) le_rfl) hK.le)
    (norm_nonneg _)))⟩

lemma Margin.strict (P : Margin b₁ K A ζ ε σ γ ρ)
    (hu : ‖u‖ ≤ Real.exp (-b₁*(t-s))*(ζ*σ/η ε) + persistent b₁ K A*σ)
    (hv : ‖v‖ ≤ σ) :
    K*η ε*(‖u‖+‖v‖+A*σ) <
      K*ζ*σ*Real.exp (-b₁*(t-s))+speedCost b₁ K A*σ*η ε := by
  have he := eta_positive P.eps
  have hh := mul_pos P.lip he
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hu hv) le_rfl) hh.le).trans_lt ?_
  unfold speedCost
  have h₀ : η ε*(ζ*σ/η ε) = ζ*σ := mul_div_cancel₀ _ he.ne'
  linarith only [mul_pos P.mass he,congrArg (fun y => K*Real.exp (-b₁*(t-s))*y) h₀]

end FoldExit.Match
