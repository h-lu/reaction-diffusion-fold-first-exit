module

public import Solution.Leakage.TwoSources

@[expose] public section

/-! # The two multiplier rows for each of the four entrance cases -/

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

inductive Branch where
  | vv
  | uv
  | uu
  | affine

def Branch.idx : Branch → Option ℕ
  | .vv => some 0
  | .uv => some 1
  | .uu => some 2
  | .affine => none

def Branch.fu : Branch → Kind
  | .vv => .general
  | .uv => .general
  | .uu => .fast
  | .affine => .general

def Branch.fv : Branch → Kind
  | .vv => .general
  | .uv => .fast
  | .uu => .constant
  | .affine => .general

def Branch.gu : Branch → Kind
  | .affine => .constant
  | i => i.fu

def Branch.gv : Branch → Kind
  | .affine => .constant
  | i => i.fv

def Branch.feedback : Branch → ℝ → ℝ
  | .vv => fun _ => 1
  | .uv => fun _ => 1
  | .uu => fun _ => 1
  | .affine => fun e => e

def rules (p : Model) (b : ℝ) (i : Branch) (c d : ℝ) (z : ℝ × ℝ) :=
  i.fu.valid (dx p.f) b 0 z ∧ i.fv.valid (dy p.f) b c z ∧
  i.gu.valid (dx p.g) b 0 z ∧ i.gv.valid (dy p.g) b d z

lemma choose_branch (p : Model) (B : Box) : ∃ i : Branch, index p B = i.idx := by
  cases h : index p B with
  | none => exact ⟨.affine,rfl⟩
  | some j =>
    have := Entry.index_lt_three h
    interval_cases j
    · exact ⟨.vv,rfl⟩
    · exact ⟨.uv,rfl⟩
    exact ⟨.uu,rfl⟩

theorem local_rules (h : Entry.RegularPoint p B.b) {i : Branch} (hi : index p B = i.idx) :
    ∃ c d, ∀ᶠ z in 𝓝 (Entry.point p B.b), rules p B.b i c d z := by
  cases i with
  | vv => exact ⟨0,0,Eventually.of_forall fun _ => ⟨trivial,trivial,trivial,trivial⟩⟩
  | uv =>
    obtain ⟨c,d,hh⟩ := finite_rules h (i:=1) hi
    exact ⟨c,d,hh.mono fun _ hz =>
      ⟨trivial,hz.1.vertical one_pos,trivial,hz.2.vertical one_pos⟩⟩
  | uu =>
    obtain ⟨c,d,hh⟩ := finite_rules h (i:=2) hi
    exact ⟨c,d,hh.mono fun _ hz => ⟨hz.1.horizontal (by decide),hz.1.constant (by decide),
      hz.2.horizontal (by decide),hz.2.constant (by decide)⟩⟩
  | affine =>
    obtain ⟨d,hh⟩ := infinite_rules h hi
    exact ⟨0,d,hh.mono fun _ hz => ⟨trivial,trivial,hz⟩⟩

lemma Branch.range (i : Branch) (he : e ∈ Ioc (0:ℝ) 1) :
    i.feedback e ∈ Icc (0:ℝ) 1 := by
  cases i <;> first | exact ⟨zero_le_one,le_rfl⟩ | exact ⟨he.1.le,he.2⟩

end FoldExit.Leakage
