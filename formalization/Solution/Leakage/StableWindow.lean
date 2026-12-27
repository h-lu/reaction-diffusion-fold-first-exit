module

public import Solution.Leakage.FourCoefficients

@[expose] public section

/-! # An entrance window shared by all ranks, small inputs and positive parameters -/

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

structure Window (ip : IncomingParams p) (B : Box) (m : Family) (E R A L d₀ : ℝ)
    (I : Branch) (c d : ℝ) : Prop where
  pos : 0 < d₀
  time : d₀ ≤ B.b/4
  slope : 0 < dissipation p B.b
  region : Region ip R
  bound : MatrixBound p (p.h-1) R ip.R_inc A L
  small : |B.b| ≤ ip.R_inc
  cover : ip.R_inc ≤ A
  pairs : pairsOn p B m E d₀ R ip.R_inc A (dampingTolerance p B.b) (rules p B.b I c d)

lemma window_exists (H : IncomingBox ip B m E D S J q₀) (hR : Region ip R)
    (heR : E ≤ R) (hh : 1 ≤ p.h) (hs : smoothBounds p B m E (p.h-1))
    (hr : 0 ≤ B.r) (hd : 0 ≤ B.δ) (hb : B.b < ip.R_inc)
    (hp : Entry.RegularPoint p B.b) (hi : index p B = I.idx) :
    ∃ A L d₀ c d, Window ip B m E R A L d₀ I c d := by
  obtain ⟨c,d,hg⟩ := local_rules hp hi
  obtain ⟨A,ha,d₀,h₁,h₂,h⟩ := pair_interval H hR heR hh hs hr hd hb hg (damping_pos ip H.hb)
  obtain ⟨L,hL⟩ := matrix_bound hR ha (p.h-1)
  exact ⟨A,L,d₀,c,d,h₁,h₂,dissipation_pos ip H.hb,hR,hL,
    by rw [abs_of_pos H.hb.1]; exact hb.le,ha,h⟩

def compared (p : Model) (B : Box) (m : Family) (n : ℕ) (e T L : ℝ) (I : Branch) (c d : ℝ)
    (x : Input) :=
  let r := m.run n e x
  let r' := m.run 0 e x
  Stable p n (p.h-1) e T (dissipation p B.b) L (I.feedback e) r r' ∧
  T ≤ min r.t r'.t ∧
  ∀ t ∈ Icc 0 T, MatrixAt p (p.h-1) e t L r r' I c d

theorem Window.comparison (W : Window ip B m E R A L d₀ I c d)
    (H : IncomingBox ip B m E D S J q₀) (hx : x ∈ ball p B) (hx' : tiny p B.b d₀ x)
    (he : e ∈ Ioo 0 E) (he' : e < d₀) (he₁ : e ≤ 1) (ht : 0 ≤ T) (hθ : e*T ≤ d₀)
    (n : ℕ) : compared p B m n e T L I c d x := by
  let r := m.run n e x
  let r' := m.run 0 e x
  have hp (s : ℝ) (hs : s ∈ Icc 0 T) := W.pairs n x hx hx' 0 x hx hx' e he he' s hs.1
    ((mul_le_mul_of_nonneg_left hs.2 he.1.le).trans hθ)
  have hm (s : ℝ) (hs : s ∈ Icc 0 T) : MatrixAt p (p.h-1) e s L r r' I c d :=
    W.bound.at_pair W.small (W.small.trans W.cover) (hp s hs).data (hp s hs).scalar
  have hle := (hp T (right_mem_Icc.mpr ht)).live
  have h := retained (H.entry n x hx e he) (H.entry 0 x hx e he) hle
  have hL := ip.rp.fc.fb.hL
  refine ⟨⟨ht,hL,W.slope,W.bound.pos.le,I.range ⟨he.1,he₁⟩,h,?_,?_,?_⟩,hle,hm⟩
  · exact fun t hs => (hm t hs).linear he.1.le (hp t hs)
  · exact fun t hs => shifted_fast hL W.region.fast (hp t hs).data h hs _
  exact fun t hs => projected_slow hL W.region.slow (hp t hs).data _

end FoldExit.Leakage
