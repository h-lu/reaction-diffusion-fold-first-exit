module

public import Solution.ReducedError.VelocityTransfer

@[expose] public section

/-! # Comparison at all fixed indices for contact values and velocities -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ReducedError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner hiding amplitude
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
open FoldExit.Recovery
variable {z' : Contact} {g₀ : Chart}
variable {gp : GraphParams p} {fc : FoldChartParams p} {n' : ℕ} {a' : ℝ}

def dataEstimate (ip : IncomingParams p) (B : Box) (m : Family) (E b : ℝ) (I : Branch)
    (j l : ℕ) (M : ℝ) :=
  ∀ {U : Set Input} {n : ℕ} {C : ℝ}, Large p n → 0 ≤ C →
    tailEstimate p B m E U (p.h-1) 2 n C →
    ∀ x ∈ U ∩ ball p B, tiny p B.b b x →
    DataGap ip n j (contact p n m x) (contact p 0 m x) (M*amplitude p n l 0 I C)

theorem Setup.data (h : Setup ip B m E b θ I) (j l : ℕ) :
    ∃ M > 0, dataEstimate ip B m E b I j l M := by
  obtain ⟨K,hK,hb⟩ := h.endpoint (j+2) l
  obtain ⟨L,hl,hd⟩ := data_gap h j l
  refine ⟨L*(1+K),by positivity,?_⟩
  intro U n C hn hc htail x hx hx'
  have h₁ := amplitude_floor p n l I hc
  have h₂ := (one_div_pos.mpr (pow_pos (q_pos p n) l)).le.trans h₁
  rw [mul_assoc]
  exact hd (h₁.trans (le_mul_of_one_le_left h₂ (le_add_of_nonneg_right hK.le))) x hx.2
    ((hb hn hc htail x hx hx').mono
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) h₂))

lemma DataGap.mono (h : DataGap ip n j z z' C) (hc : C ≤ A) :
    DataGap ip n j z z' A :=
  ⟨h.toContactGap.mono hc,h.fast.mono hc,h.drift.mono hc,h.velocity.mono hc⟩

lemma DataGap.drop (h : DataGap ip n j z z' C) (hi : i ≤ j) :
    DataGap ip n i z z' C :=
  ⟨h.toContactGap.drop hi,h.fast.drop hi,h.drift.drop hi,h.velocity.drop hi⟩

end FoldExit.ReducedError
