module

public import Solution.Match.TimeModulus

@[expose] public section

/-! # Joining earlier and later estimates at a common physical displacement -/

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

structure Bridge (h : Setup ip B m E b θ I) (a ε δ Y L : ℝ) (q r : Run)
    (s t' t c σ γ T : ℝ) (o : ℝ → ℝ) (v : X) : Prop where
  close : Close p B ε δ Y L q r t' t c σ γ T o v
  before : Slab h a ε r q (c*σ/ε) s t
  full : Slab h a ε r q (actualGap q r) s r.t
  unit : ε ≤ 1
  history : Sustained p r q (c*σ/ε) s t (γ*σ/ε)

lemma Bridge.old (P : Bridge h a ε δ Y L q r s t' t c σ γ T o v)
    (hK : 0 < K) (H : Modulus h a K)
    (hy : S ∈ Icc s t) (hj : j ≤ 2)
    (hb : Fields p j (ux r q (c*σ/ε) S) (vx r q (c*σ/ε) S) (γ*σ/ε)) :
    Fields p j (ux r q (actualGap q r) S) (vx r q (actualGap q r) S)
      ((4*K+1)*(γ*σ)/ε) := by
  have hh := P.close.old_gap S
  have hn := (abs_nonneg _).trans hh
  have hf := P.before.first _ hy
  have ht := P.full.second S ⟨hy.1,hy.2.trans (P.before.first _ (right_mem_Icc.mpr P.before.order)).clock.2⟩
  exact move_fields hK H P.unit hf hf (P.before.second _ hy) ht (by simpa using hn)
    (hh.trans (by linarith only [hn])) hj hb

lemma Bridge.newer (P : Bridge h a ε δ Y L q r s t' t c σ γ T o v)
    (hK : 0 < K) (H : Modulus h a K) (hy : S ∈ Icc t r.t) :
    Fields p 0 (ux r q (actualGap q r) S) (vx r q (actualGap q r) S)
      ((4*K+1)*(γ*σ)/ε) := by
  have Q := P.close
  obtain ⟨x,hx,h₁,h₂⟩ := Q.select hy
  have he := P.before.eps
  have hu := Q.clock.range hx
  have hr := P.full.first (o x) ⟨P.before.order.trans
    (Q.rightStart.trans (Q.clock.mono (left_mem_Icc.mpr Q.start.2) hx hx.1)),hu.2⟩
  have hb := P.before.second t (right_mem_Icc.mpr P.before.order)
  have hl := Q.leftStart.trans hx.1
  have hq : Visit h a ε q x := ⟨hb.data,hb.param,⟨hb.clock.1.trans hl,hx.2⟩,
    hb.late.trans (mul_le_mul_of_nonneg_left hl he.le)⟩
  have ht : S ∈ Icc s r.t := ⟨P.before.order.trans hy.1,hy.2⟩
  exact move_fields hK H P.unit hr (P.full.first _ ht) hq (P.full.second _ ht) h₁ h₂
    (by decide) ⟨sob_zero.mpr ((le_div_iff₀' he).mpr (Q.fast _ hx)),
      sob_zero.mpr ((le_div_iff₀' he).mpr (Q.slow _ hx))⟩

lemma Bridge.sustained (P : Bridge h a ε δ Y L q r s t' t c σ γ T o v)
    (hK : 0 < K) (H : Modulus h a K) :
    Sustained p r q (actualGap q r) s r.t ((4*K+1)*(γ*σ)/ε) := by
  refine ⟨P.old hK H (left_mem_Icc.mpr P.before.order) le_rfl P.history.1,?_⟩
  intro y hy
  rcases le_total y t with hx|hx
  · have hi : y ∈ Icc s t := ⟨hy.1,hx⟩
    have hd := P.history.2 _ hi
    have hu := P.old hK H hi (by decide : 0 ≤ 2) ⟨sob_zero.mpr hd.1,sob_zero.mpr hd.2⟩
    exact ⟨hu.fast.norm,hu.slow.norm⟩
  have hu := P.newer hK H ⟨hx,hy.2⟩
  exact ⟨hu.fast.norm,hu.slow.norm⟩

end FoldExit.Match
