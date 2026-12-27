module

public import Solution.SmoothInput.ResponseTests

public section

/-! # The parameter interval precedes the datum and the tolerance -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
variable {U : Set X} {F : ℕ → X → ℝ → Exit}
variable {A : Airy} {D : ℕ → Input → Exit} {Y : ℝ} {r₁ r₂ : Run}
variable {H₀ : ℕ} {P : ℝ → Exit}
open FoldExit.Tails
variable {Z : Contact} {n₀ : ℕ}
open FoldExit.Accuracy
variable {B₁ : LagBall ip} {S : StripData ip B₁ B.b} {J₁ : LagRates} {q₀ : ℝ} {Z' : Contact}

lemma subbox_realizes (hf : realizes p B m E') (hr : r ≤ B.r) (hd : δ ≤ B.δ) :
    realizes p ⟨B.b,B.ρ,r,δ⟩ m E' := by
  obtain ⟨he,c,hc,d,hd',hh⟩ := hf
  refine ⟨he,c,hc,d,hd.trans_lt hd',?_⟩
  intro n
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh n
  exact ⟨h₁,h₂,h₃,fun x hx => h₄ _ (subball hr hd hx)⟩

theorem limits_on_subboxes (ha : admissible p) (hp : p.H = 0)
    (J : Upper.Context h) (hw : B.δ < W.radius) (q : Interval h E')
    (L : laws ha.1 B m b E' H₀) (hr : r ∈ Ioc 0 B.r) (hd : δ ∈ Ioc 0 B.δ) :
    limits p ⟨B.b,B.ρ,r,δ⟩ E' := by
  have hb := h.near.pos
  refine ⟨m,subbox_realizes q.family hr.2 hd.2,min r b,⟨lt_min hr.1 hb,min_le_left _ _⟩,?_⟩
  intro a hne ha' tol ht
  obtain ⟨hr',hb'⟩ := lt_min_iff.mp ha'
  have hδ := lt_min ht (lt_min hd.1 hb)
  obtain ⟨U,Q⟩ := patch_exists ha hp J hw hne (hr'.trans_le hr.2) hδ
  obtain ⟨v,hv,hm,hs,N,hn,hg,hj,hi⟩ :=
    Q.fixed_input J hw q L hb' ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ht',hd'⟩ := lt_min_iff.mp (Q.near v hv hm).1
  exact ⟨v,N,profile ha.1 B m a v,⟨hm,((flat_distance _ _).trans_lt hr').le,
    (lt_min_iff.mp hd').1.le⟩,ht',hs,hn,hn.tendsto_atTop,hg,hj,hi⟩

end FoldExit.SmoothInput
