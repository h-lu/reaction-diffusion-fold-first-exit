module

public import Solution.Recovery.RaiseDifference

@[expose] public section

/-! # Full positive-time comparison at the restart section -/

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

def sectionEstimate (p : Model) (B : Box) (m : Family) (E d₀ θ : ℝ) (I : Branch)
    (j l : ℕ) (M : ℝ) :=
  ∀ {U : Set Input} {n : ℕ} {C : ℝ}, Large p n → 0 ≤ C →
    tailEstimate p B m E U (p.h-1) 2 n C →
    ∀ x ∈ U ∩ ball p B, tiny p B.b d₀ x → ∀ e ∈ Ioo 0 E, e < d₀ → e ≤ 1 →
    let T := θ/e
    let r := m.run n e x
    let r' := m.run 0 e x
    T ≤ min r.t r'.t ∧ atDistance p j r r' T (M*amplitude p n l e I C)

theorem positive_restart (W : Window ip B m E R A L d₀ I c d)
    (H : IncomingBox ip B m E D S J q₀) (hh : 1 ≤ p.h) (heR : E ≤ R)
    (hs : smoothBounds p B m E (p.h-1)) (hθ : Width (dissipation p B.b) L d₀ θ) (j l : ℕ) :
    ∃ M > 0, sectionEstimate p B m E d₀ θ I j l M := by
  obtain ⟨M,hm,hb⟩ := entrance_ambient W H hh hs hθ l
  have hp := hθ.pos
  obtain ⟨K,hK,hi⟩ := positive_orders H W.region heR hs
    (show θ/2 ∈ Ioc (0:ℝ) 1 from ⟨half_pos hp,(half_le_self hp.le).trans hθ.one⟩) j l
    (show θ/8 ∈ Ioc (0:ℝ) 1 from ⟨by positivity,by linarith only [hθ.one]⟩)
  refine ⟨K*(1+M),by positivity,?_⟩
  intro U n C hn hc htail x hx hx' e he he' he₁ T r r'
  obtain ⟨ht,hd⟩ := hb hn hc htail x hx hx' e he he' he₁
  have hT : e*T = θ := mul_div_cancel₀ _ he.1.ne'
  have hT' : 0 < T := div_pos hp he.1
  have ha := amplitude_pos hc p n l he.1 I
  refine ⟨ht,?_⟩
  rw [mul_assoc]
  refine hi n x hx.2 e he he₁ (7*T/8) T _ (by positivity) (by linarith only [hT,hp]) ht
    ?_ ?_ T (right_mem_Icc.mpr (by linarith only [hT'])) (by linarith only [hT])
  · exact (le_add_of_nonneg_left (mul_nonneg hc (entryRate_pos p n he.1 I).le)).trans
      (le_mul_of_one_le_left ha.le (le_add_of_nonneg_right hm.le))
  · intro t ht'
    exact (hd t ht').mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ha.le)

end FoldExit.Recovery
