module

public import Solution.Leakage.StableWindow

@[expose] public section

/-! # The forcing terms furnished by the omitted PDE tail -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Leakage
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

def source (p : Model) (n k : ℕ) (e L C : ℝ) (i₁ i₂ : Kind) (t : ℝ) :=
  L*(weight p n k*C)*mainTerm p n i₁ i₂ e t
def transient (p : Model) (n k : ℕ) (e L C : ℝ) (i₁ i₂ : Kind) (t : ℝ) :=
  L*(weight p n k*C)*bandTerm p n i₁ i₂ e t

lemma actual_remainders (hL : 0 < p.L) (hn : 2 ≤ n) (he : 0 < e) (hl : 0 ≤ L) (hc : 0 ≤ C)
    (hm : ∀ t ∈ Icc 0 T, MatrixAt p k e t L r r' I c d)
    (h : ∀ t ∈ Icc 0 T, Decayed p n 0 k 2 r' e t C) :
    Remainders p n (k+2) e T (μ p (n/2)) r r'
      (source p n k e L C I.fu I.fv) (transient p n k e L C I.fu I.fv)
      (source p n k e L C I.gu I.gv) (transient p n k e L C I.gu I.gv) := by
  have hp := mul_nonneg hl (mul_nonneg (weight_pos p n k).le hc)
  exact ⟨(majorant_main _ _ _ _ he.le _).left hp,(majorant_band _ _ _ _ he.le _).left hp,
    (majorant_main _ _ _ _ he.le _).left hp,(majorant_band _ _ _ _ he.le _).left hp,
    fun t ht => sends_pair hL hn (h t ht) (hm t ht).fu (hm t ht).fv,
    fun t ht => sends_pair hL hn (h t ht) (hm t ht).gu (hm t ht).gv⟩

theorem compared.coupled (h : compared p B m n e T L I c d x) (hn : 2 ≤ n)
    (hx : x ∈ U ∩ ball p B) (he : e ∈ Ioo 0 E) (hc : 0 ≤ C)
    (ht : tailEstimate p B m E U (p.h-1) 2 n C) :
    let r := m.run n e x
    let r' := m.run 0 e x
    let k := p.h-1
    Coupled T e (dissipation p B.b) L (I.feedback e) (μ p (n/2))
      (component p (k+2) (errU n r r')) (component p (k+2) (errV n r r'))
      (source p n k e L C I.fu I.fv) (transient p n k e L C I.fu I.fv)
      (source p n k e L C I.gu I.gv) (transient p n k e L C I.gu I.gv) := by
  have h₂ := h.2.1.trans (min_le_right _ _)
  have hd := fun t (hs : t ∈ Icc 0 T) => ht 0 x hx e he t ⟨hs.1,hs.2.trans h₂⟩
  exact h.1.coupled le_rfl (mu_pos h.1.hL (by omega : 0 < n/2))
    (actual_remainders h.1.hL hn he.1 h.1.lip hc h.2.2 hd)

end FoldExit.Leakage
