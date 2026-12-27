module

public import Solution.ReducedError.ContactEstimate

@[expose] public section

/-! # Existence and regularity of a common neighborhood of reduced contact data -/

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

theorem setup_exists (ha : admissible p) (H : IncomingBox ip B m E D S J q₀)
    (hR : Region ip R) (he : E ≤ 1) (heR : E ≤ R)
    (hr : 0 ≤ B.r) (hd : 0 ≤ B.δ) (hb : B.b < ip.R_inc)
    (hp : Entry.RegularPoint p B.b) (hi : index p B = I.idx) :
    ∃ b θ, Nonempty (Setup ip B m E b θ I) := by
  have hs := entrance_regularity ha.2.1 hR H he heR hr
  obtain ⟨A,L,d₀,c,d,W⟩ := window_exists H hR heR ha.2.1 hs hr hd hb hp hi
  obtain ⟨θ,hθ⟩ := width_exists W.slope W.bound.pos W.pos
  obtain ⟨b,hb',δ,K,hf⟩ := near_folds ha H W.pos
  exact ⟨b,θ,⟨⟨D,S,J,q₀,R,A,L,d₀,c,d,δ,K,ha.2.1,H,W,heR,hs,hθ,hf,hb'.2⟩⟩⟩

abbrev meanAt (ip : IncomingParams p) (n : ℕ) (z : Contact) := critical (buildChart ip.rp.fc n) z
abbrev shapeAt (ip : IncomingParams p) (n : ℕ) (z : Contact) := resting (buildChart ip.rp.fc n) z
abbrev driftAt (ip : IncomingParams p) (n : ℕ) (z : Contact) :=
  FoldExit.G p n 0 (shapeAt ip n z) z.v

lemma shape_eq (h : ReducedWindow ip D n B.b c δ z w) :
    shapeAt ip n z = redFast ip n z z.T := by
  rw [shapeAt,resting,← h.contact_low]
  rfl

lemma contact_equilibrium (h : ReducedWindow ip D n B.b c δ z w) :
    Equilibrium ip n (meanAt ip n z) (shapeAt ip n z) z.v := by
  rw [shape_eq h,meanAt,← h.contact_low]
  exact red_equilibrium h (right_mem_Icc.mpr h.red.1.le)

lemma contact_lap (h : ReducedWindow ip D n B.b c δ z w) :
    lap p z.v (z.V - driftAt ip n z) := by
  rw [driftAt,shape_eq h]
  exact h.red.2.2.2.2.2.2.1

lemma Setup.shapes (h : Setup ip B m E b θ I) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ n, ∀ x ∈ ball p B, let z := contact p n m x
      Fields p j (shapeAt ip n z) z.v A := by
  obtain ⟨A,hA,hb⟩ := reduced_regularity h.H h.smooth ⟨h.width.pos,h.width.one⟩ h.time.2 j
  refine ⟨A,hA,?_⟩
  intro n x hx z
  have hy := input_red h.H n hx
  have ht := h.first hx n
  rw [shape_eq hy]
  exact hb n x hx z.T (right_mem_Icc.mpr hy.red.1.le) (ht.le.trans (min_le_left _ _))

lemma Setup.velocities (h : Setup ip B m E b θ I) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ n, ∀ x ∈ ball p B, Sob p j (contact p n m x).V A := by
  obtain ⟨A,hA,hb⟩ := h.shapes (j+2)
  obtain ⟨M,hm,hc⟩ := h.W.region.source j
  refine ⟨A+M*(1+A),by positivity,?_⟩
  intro n x hx
  have hy := input_red h.H n hx
  have he := contact_equilibrium hy
  have hu := hb n x hx
  have hf := (hc n (e:=0) (by rw [abs_zero]; exact h.W.region.pos.le) he.fast.le he.slow.le
    (hu.drop (by omega))).slow
  have hs := sob_add (lap_estimate hu.slow (contact_lap hy)) hf
  rwa [sub_add_cancel] at hs

end FoldExit.ReducedError
