module

public import Solution.Match.MatchingHistory

@[expose] public section

/-! # Sobolev comparison after changing evaluation times -/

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

def Modulus (h : Setup ip B m E b θ I) (a K : ℝ) :=
  ∀ {r ε t s}, Visit h a ε r s → Visit h a ε r t → ε ≤ 1 →
    Fields p 2 (r.u t-r.u s) (r.v t-r.v s) (K*|t-s|)

lemma modulus_exists (h : Setup ip B m E b θ I) (ha : a ∈ Ioc (0:ℝ) 1) :
    ∃ K > (0:ℝ), Modulus h a K := by
  obtain ⟨K,hK,hb⟩ := increments h ha 2
  refine ⟨K,hK,?_⟩
  intro r ε t s P Q he
  obtain ⟨hu,hv⟩ := hb P Q
  exact ⟨hu,hv.mono (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) he) hK.le)⟩

lemma move_fields (hK : 0 < K) (H : Modulus h a K) (he : ε ≤ 1)
    (hs : Visit h a ε r s) (ht : Visit h a ε r t)
    (hs' : Visit h a ε q s') (ht' : Visit h a ε q t')
    (h₁ : |ε*(s-t)| ≤ A) (h₂ : |ε*(s'-t')| ≤ 3*A)
    (hj : j ≤ 2) (hb : Fields p j (q.u s'-r.u s) (q.v s'-r.v s) (A/ε)) :
    Fields p j (q.u t'-r.u t) (q.v t'-r.v t) ((4*K+1)*A/ε) := by
  have hp := hs.param.1
  rw [abs_mul,abs_of_pos hp,← le_div_iff₀' hp] at h₁
  rw [abs_mul,abs_of_pos hp,abs_sub_comm,← le_div_iff₀' hp] at h₂
  have h₃ := ((H ht hs he).drop hj).mono (mul_le_mul_of_nonneg_left h₁ hK.le)
  have h₄ := ((H hs' ht' he).drop hj).mono (mul_le_mul_of_nonneg_left h₂ hK.le)
  have hu := sob_add (sob_add h₄.fast hb.fast) h₃.fast
  have hv := sob_add (sob_add h₄.slow hb.slow) h₃.slow
  rw [show (4*K+1)*A/ε = K*(3*A/ε) + A/ε + K*(A/ε) by ring]
  simp only [sub_add_sub_cancel] at hu hv
  exact ⟨hu,hv⟩

lemma current_slab (P : Slab h a ε r q (c*σ/ε) s t)
    (ht : t ≤ r.t) (h₀ : a/ε ≤ s+actualGap q r) (ha : 0 < a) :
    Slab h a ε r q (actualGap q r) s r.t := by
  have he := P.eps
  have h₁ := P.first _ (left_mem_Icc.mpr P.order)
  have h₂ := P.second _ (left_mem_Icc.mpr P.order)
  refine ⟨P.order.trans ht,?_,?_⟩
  · intro y hy
    exact ⟨h₁.data,h₁.param,⟨h₁.clock.1.trans hy.1,hy.2⟩,h₁.late.trans
      (mul_le_mul_of_nonneg_left hy.1 he.le)⟩
  intro y hy
  have hh := h₀.trans (add_le_add_left hy.1 _)
  refine ⟨h₂.data,h₂.param,⟨(div_pos ha he).le.trans hh,?_⟩,(div_le_iff₀' he).mp hh⟩
  unfold actualGap
  linarith only [hy.2]

end FoldExit.Match
