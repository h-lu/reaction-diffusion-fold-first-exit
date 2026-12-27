module

public import Solution.ReducedError.CommonReduced

@[expose] public section

/-! # Rate of propagation along the actual pair of reduced paths -/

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

def commonEstimate (p : Model) (B : Box) (m : Family) (E d₀ θ : ℝ) (I : Branch)
    (j l : ℕ) (M : ℝ) :=
  ∀ {U : Set Input} {n : ℕ} {C : ℝ}, Large p n → 0 ≤ C →
    tailEstimate p B m E U (p.h-1) 2 n C →
    ∀ x ∈ U ∩ ball p B, tiny p B.b d₀ x →
    let z := contact p n m x
    let z' := contact p 0 m x
    ∀ t ∈ Icc θ (min z.T z'.T),
      Sob p j (z'.path t - z.path t) (M*amplitude p n l 0 I C)

lemma amplitude_floor (p : Model) (n l : ℕ) (I : Branch) (hc : 0 ≤ C) :
    1/q p n^l ≤ amplitude p n l 0 I C := by
  have hp : 0 ≤ entryRate p n 0 I := by
    unfold entryRate
    split
    · exact (Estimate.resolution_pos _ _ _ le_rfl).le
    · simp
  exact le_add_of_nonneg_left (mul_nonneg hc hp)

theorem reduced_common (W : Window ip B m E R A L d₀ I c d)
    (H : IncomingBox ip B m E D S J q₀) (hh : 1 ≤ p.h) (heR : E ≤ R)
    (hs : smoothBounds p B m E (p.h-1)) (hθ : Width (dissipation p B.b) L d₀ θ) (j l : ℕ) :
    ∃ M > 0, commonEstimate p B m E d₀ θ I j l M := by
  have ht : θ ∈ Ioc 0 (B.b/2) :=
    ⟨hθ.pos,hθ.window.trans (W.time.trans (by linarith only [H.hb.1]))⟩
  obtain ⟨K,hK,hb⟩ := positive_restart W H hh heR hs hθ j l
  obtain ⟨M,hm,hp⟩ := slow_propagate H W.region hs ht j l
  refine ⟨M*(2+K),by positivity,?_⟩
  intro U n C hn hc h x hx hx' z z' t htx
  have hs₀ := reduced_restart H ht W.pos hb hn hc h hx hx'
  rw [mul_assoc,add_mul]
  exact hp (amplitude_floor p n l I hc) x hx.2 hs₀.slow t htx

end FoldExit.ReducedError
