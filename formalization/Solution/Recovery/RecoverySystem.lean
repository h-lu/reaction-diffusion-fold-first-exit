module

public import Solution.Recovery.IntervalForcing

@[expose] public section

/-! # Restrict the error equations and commute with negative-order lifts -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Recovery
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}
open FoldExit.Dual
variable {F G H U₁ V₁ F₁ G₁ : ℝ → ℝ} {σ τ η₀ : ℝ}
open FoldExit.Convolution
variable {P : ℝ × ℝ → Prop} {B₁ B₂ A₁ A₂ : ℝ}
variable {i₁ i₂ : Kind}
variable {I : Branch}
open FoldExit.Leakage

structure Controlled (p : Model) (n k : ℕ) (e T γ L : ℝ) (I : Branch) (r r' : Run) : Prop where
  stable : Stable p n k e T γ L (I.feedback e) r r'
  one : e ≤ 1
  matrix : ∃ c d, ∀ t ∈ Icc 0 T, MatrixAt p k e t L r r' I c d

lemma of_compared (h : compared p B m n e T L I c d x) (he : e ≤ 1) :
    Controlled p n (p.h-1) e T (dissipation p B.b) L I (m.run n e x) (m.run 0 e x) :=
  ⟨h.1,he,⟨c,d,h.2.2⟩⟩

lemma Controlled.system (h : Controlled p n k e T γ L I r r') (hj : j ≤ k+2)
    (hs : s ∈ Icc 0 T) (hδ : 0 ≤ δ) (hd : ∀ t ∈ Icc s T, excess p n j r' t ≤ δ) :
    System p n e γ L (I.feedback e) s T (L*δ)
      (fun t => lower p j (driftU p n e r r' t))
      (fun t => lower p j (e • driftV p n e r r' t))
      (fun t => lower p j (errU n r r' t))
      (fun t => lower p j (errV n r r' t)) := by
  obtain ⟨c,d,hb⟩ := h.matrix
  have he := h.stable.diff.pos
  have hu := mild_restrict_right zero_le_one hs.1 hs.2 h.stable.diff.fast
  have hv := mild_restrict_right he.le hs.1 hs.2 h.stable.diff.slow
  have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.1
  exact ⟨he,h.stable.shift,h.stable.lip,mul_nonneg h.stable.lip hδ,
    feedback_lower I h.one,h.stable.feedback.2,lower_mild zero_le_one hu j,lower_mild he.le hv j,
    (lower p j).continuous.comp_continuousOn (h.stable.diff.contF.mono hsub),
    (lower p j).continuous.comp_continuousOn (h.stable.diff.contG.mono hsub),
    fun t ht => shifted_bound h.stable hj (hb t (hsub ht)) (hsub ht) (hd t ht),
    fun t ht => slow_bound h.stable hj (hb t (hsub ht)) (hsub ht) (hd t ht)⟩

lemma excess_ambient (p : Model) (n j : ℕ) (r : Run) (t : ℝ) :
    excess p n j r t ≤ ‖high n (r.u t)‖ + ‖high n (r.v t)‖ :=
  add_le_add (sob_lower p j _).norm (sob_lower p j _).norm

lemma weighted_unfold (p : Model) (n : ℕ) (e : ℝ) (I : Branch) (r r' : Run) (s : ℝ) :
    weightedError p n e I r r' s =
      I.feedback e*component p (p.h-1+2) (errU n r r') s +
      component p (p.h-1+2) (errV n r r') s := rfl

theorem delayed_weak (h : Controlled p n (p.h-1) e T γ L I r r')
    (hθ : Width γ L d₀ θ) (hT : e*T = θ) (hs : s ∈ Icc (T/4) (T/2))
    (hδ : 0 ≤ δ) (hd : ∀ t ∈ Icc (T/4) T, ‖high n (r'.u t)‖ + ‖high n (r'.v t)‖ ≤ δ)
    (ht : t ∈ Icc (3*T/4) T) :
    errSize p n (p.h-1+2) r r' t ≤
      delayCost γ L (θ/4)*(weightedError p n e I r r' s + 2*(L*δ)) := by
  have ht' := h.stable.length
  have he := h.stable.diff.pos
  have hs' : s ∈ Icc 0 T := ⟨by linarith only [ht',hs.1],hs.2.trans (half_le_self ht')⟩
  have hy := h.system le_rfl hs' hδ
    (fun t ht => (excess_ambient _ _ _ _ _).trans (hd t ⟨hs.1.trans ht.1,ht.2⟩))
  have h₁ : e*(T-s) ≤ θ := (mul_le_mul_of_nonneg_left (sub_le_self T hs'.1) he.le).trans_eq hT
  have h₂ : θ/4 ≤ e*(t-s) := by
    linarith only [hT,mul_le_mul_of_nonneg_left ht.1 he.le,mul_le_mul_of_nonneg_left hs.2 he.le]
  exact hy.delayed hθ h₁ ⟨by linarith only [ht',hs.2,ht.1],ht.2⟩
    (by have := hθ.pos; positivity) h₂

end FoldExit.Recovery
