module

public import Solution.Upper.DiagonalBound

@[expose] public section

/-! # The affine comparison up to the additional analytic estimate -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Upper
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.AiryAsymp
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError FoldExit.Transport
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T e σ L c r δ : ℝ} {x : Input} {U : Set Input}
  {i j n N l d : ℕ} {h : Setup ip B m E b θ I} {P : Paths h l e σ}
  {G₀ : SpatialWindow ip} {H : OperatorWindow ip} {f : ℕ → Input → Exit} {A₀ : Airy}

def thirdRate (p : Model) (B : Box) (f : ℕ → Input → Exit) :=
  ∃ C > (0:ℝ), ∀ n > 0, ∀ x ∈ ball p B, size (f n x-f 0 x) ≤ C/q p n^p.h

lemma powerData.rate (hw : powerData p B m A₀ f E') (he' : 0 < E')
    (ht : expansion p B m A₀ f E') : thirdRate p B f := by
  obtain ⟨M,hM,hm⟩ := hw.third he' ht
  exact ⟨M,hM,fun n hn x hx => (hm n hn x hx).trans
    (div_le_div_of_nonneg_left hM.le (pow_pos (q_pos p n) _)
      (pow_le_pow_right₀ (q_ge_one p n) (Nat.le_succ _)))⟩

structure System (p : Model) (B : Box) (m : Family) (E' : ℝ) (f : ℕ → Input → Exit) : Prop where
  realized : realizes p B m E'
  asymptotic : expansion p B m standardAiry f E'
  correction : thirdRate p B f

def exponential (p : Model) (B : Box) (m : Family) (f : ℕ → Input → Exit) :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ n > 0, ∀ x ∈ ball p B,
    leading (terms p n B m standardAiry f x) (terms p 0 B m standardAiry f x) ≤
      C * Real.exp (-c*n)

theorem System.affine (W : System p B m E' f) (hp : powerData p B m standardAiry f E')
    (hi : index p B = none) (hr : Entry.RegularPoint p B.b)
    (hx : analyticZero p → exponential p B m f) : comparison p B E' := by
  refine ⟨hr.affine,m,standardAiry,f,W.realized,standardAiry_ok,W.asymptotic,W.correction,?_⟩
  rw [hi]
  exact ⟨hp,hx⟩

theorem Context.affine (F : Context h) (hi : I.idx = none) :
    ∃ E' ∈ Ioc 0 E, ∃ f, ∀ r ≤ min B.r b, ∀ δ ≤ min B.δ b,
      let D : Box := ⟨B.b,B.ρ,r,δ⟩
      System p D m E' f ∧ powerData p D m standardAiry f E' := by
  obtain ⟨E₁,h₁,f,_,hu⟩ := F.box.full h.hh F.space F.op
  obtain ⟨E₂,h₂,hv⟩ := affine_upper h F.box F.space F.op hi
  have he : min E₁ E₂ ∈ Ioc 0 E₁ := ⟨lt_min h₁.1 h₂.1,min_le_left _ _⟩
  refine ⟨min E₁ E₂,⟨he.1,he.2.trans h₁.2⟩,f,?_⟩
  intro r hr δ hd D
  obtain ⟨hw,_,_,ht⟩ := hu r (le_min_iff.mp hr).1 δ (le_min_iff.mp hd).1
  have H := restrict_expansion ht he.2
  have hp : powerData p D m standardAiry f (min E₁ E₂) :=
    exceptional_power h F.box F.op hi hr hd H (hv.restrict (min_le_right _ _))
  exact ⟨⟨restrict_realizes hw he,H,hp.rate he.1 H⟩,hp⟩

end FoldExit.Upper
