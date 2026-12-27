module

public import Solution.Leakage.ResolutionMass

@[expose] public section

/-! # Uniform selection of the slow-time restart interval -/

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

structure Width (γ L d₀ θ : ℝ) : Prop where
  pos : 0 < θ
  one : θ ≤ 1
  window : θ ≤ d₀
  absorb : θ*L*(coupling γ L + 1) ≤ 1/2

lemma width_exists (hγ : 0 < γ) (hl : 0 < L) (hd : 0 < d₀) :
    ∃ θ, Width γ L d₀ θ := by
  have h₁ := coupling_ge hγ hl.le
  have hk : 0 < L*(coupling γ L+1) := mul_pos hl (by linarith only [h₁])
  let θ := min (min 1 d₀) ((1/2)/(L*(coupling γ L+1)))
  have hp : 0 < θ := by unfold θ; positivity
  exact ⟨θ,hp,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),by
      rw [mul_assoc]
      exact (le_div_iff₀ hk).mp (min_le_right _ _)⟩

def starts (p : Model) (n : ℕ) (m : Family) (x : Input) (e θ K : ℝ) (I : Branch) :=
  let r := m.run n e x
  let r' := m.run 0 e x
  θ/e ≤ min r.t r'.t ∧ ∃ s ∈ Icc (θ/e/4) (θ/e/2),
    weightedError p n e I r r' s ≤ K*entryRate p n e I

theorem Window.restart (W : Window ip B m E R A L d₀ I c d)
    (H : IncomingBox ip B m E D S J q₀) (hh : 1 ≤ p.h)
    (hθ : Width (dissipation p B.b) L d₀ θ) (hn : Large p n)
    (hx : x ∈ U ∩ ball p B) (hx' : tiny p B.b d₀ x)
    (he : e ∈ Ioo 0 E) (he' : e < d₀) (he₁ : e ≤ 1)
    (hc : 0 ≤ C) (ht : tailEstimate p B m E U (p.h-1) 2 n C) :
    starts p n m x e θ (restartCost (dissipation p B.b) L θ*C) I := by
  have hT := div_pos hθ.pos he.1
  have ht' := mul_div_cancel₀ θ he.1.ne'
  have h := W.comparison H hx.2 hx' he he' he₁ hT.le (ht'.trans_le hθ.window) n
  refine ⟨h.2.1,?_⟩
  have hy := h.restart hn hh hx he he₁ hc ht hT (ht'.trans_le hθ.one)
    (by rw [ht']; exact hθ.absorb)
  rwa [ht'] at hy

end FoldExit.Leakage
