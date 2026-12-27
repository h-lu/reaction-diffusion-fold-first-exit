module

public import Solution.Match.MatchedStart

public section

/-! # The initial errors of the matched system -/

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

lemma begin_pair (P : Room p B ε δ Y L q r s (c*σ/ε) t ρ)
    (hσ : 0 < σ) (hk : 5*K ≤ ζ ∧ 16*K ≤ ζ ∧ 32*Y*K+K ≤ ζ ∧ K ≤ ζ)
    (hb : 16*K*σ ≤ ρ/8*η ε^2)
    (hu : ‖ux r q (c*σ/ε) t‖ ≤ K*σ/η ε)
    (hv : ‖vx r q (c*σ/ε) t-σ • w‖ ≤ K*σ) :
    ∃ T o, Begun p B ε δ Y L q r s t ρ c σ ζ T o w := by
  let a := mean q (t+c*σ/ε)
  let b := mean r t
  have h₀ := short_arc P.left P.width P.first P.gap₁.1
  have h₁ := short_arc P.right P.width P.second P.gap₂.1
  have he := P.left.eps
  have hη := eta_positive he
  have ht : max a b ≤ B.ρ :=
    max_le (h₀.forward (left_mem_Icc.mpr h₀.time.le)).2 (h₁.forward (left_mem_Icc.mpr h₁.time.le)).2
  have hx : |a-b| ≤ K*(σ/η ε) := by
    rw [← mul_div_assoc]
    exact (ax_le _ _ _ _).trans hu
  have hf : max a b-a ≤ K*(σ/η ε) := by
    rw [← max_sub_sub_right,sub_self]
    exact max_le ((abs_nonneg _).trans hx) (by linarith only [(abs_le.mp hx).1])
  have hg : max a b-b ≤ K*(σ/η ε) := by
    rw [← max_sub_sub_right,sub_self]
    exact max_le (le_trans (le_abs_self _) hx) ((abs_nonneg _).trans hx)
  obtain ⟨T,ht₁,he₁,_,hc,hu₁,hv₁⟩ := h₀.advance ⟨le_max_left _ _,ht⟩ hf hb
  obtain ⟨T',ht₂,he₂,_,hc',hu₂,hv₂⟩ := h₁.advance ⟨le_max_right _ _,ht⟩ hg hb
  have h₃ : T ∈ Icc s q.t := ⟨P.first.trans ht₁.1,ht₁.2⟩
  have h₄ : T' ∈ Icc s r.t := ⟨P.second.trans ht₂.1,ht₂.2⟩
  obtain ⟨o,ho,he'⟩ := match_clock P.left P.right h₃ h₄ (he₁.trans he₂.symm)
  have hh := mul_le_mul_of_nonneg_right hk.2.1 hσ.le
  refine ⟨T,o,⟨P.toTwin,h₃,ho⟩,ht₁.1,he'.symm ▸ ht₂.1,by rw [he']; exact hc'.trans hh,
    (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ht₁.1) hη.le).trans P.gap₁.2,?_,?_,?_⟩
  · rw [fastGap,he']
    exact (triangle hu₁ hu hu₂).trans ((le_of_eq (by ring :
      _ = 5*K*σ/η ε)).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk.1 hσ.le) hη.le))
  · rw [slowGap,he']
    exact (shifted_triangle hv₁ hv hv₂).trans ((le_of_eq (by ring :
      _ = (32*Y*K+K)*σ)).trans (mul_le_mul_of_nonneg_right hk.2.2.1 hσ.le))
  rw [timeGap,he']
  exact advance_error he ht₁.1 ht₂.1 (hc.trans hh) (hc'.trans hh)

end FoldExit.Match
