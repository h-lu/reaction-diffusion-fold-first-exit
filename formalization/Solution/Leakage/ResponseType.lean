module

public import Solution.Leakage.Transfer

@[expose] public section

/-! # The three possible multiplier behaviors on a local segment -/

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

inductive Kind where
  | general
  | fast
  | constant

def Kind.main (i : Kind) (p : Model) (n : ℕ) (e t : ℝ) :=
  match i with
  | .general => 1
  | .fast => perturbed p (n/2) e t
  | .constant => |e|

def Kind.transient : Kind → ℝ
  | .fast => 1
  | .general => 0
  | .constant => 0

def Kind.valid (i : Kind) (φ : Reaction) (b c : ℝ) (z : ℝ × ℝ) : Prop :=
  match i with
  | .general => True
  | .fast => frozenAt φ b z
  | .constant => zeroParam φ z = c

lemma Kind.positive (i : Kind) (p : Model) (n : ℕ) (e : ℝ) (ht : 0 ≤ t) :
    0 ≤ i.main p n e t := by
  cases i
  · exact zero_le_one
  · exact (perturbed_pos _ _ _ ht).le
  exact abs_nonneg _

lemma Kind.nn (i : Kind) : 0 ≤ i.transient := by cases i <;> simp [transient]

structure Coefficient (p : Model) (k : ℕ) (e t L : ℝ) (w : X) (i : Kind) (c : ℝ) : Prop where
  full : controls p k w L
  centered : i = .constant → controls p k (w-flat c) (L*|e|)
  band : i = .fast → ∀ N > 0, controls p k (high N w) (L*perturbed p N e t)

variable {i₁ i₂ : Kind}

lemma Coefficient.mono (h : Coefficient p k e t L w i₁ c) (ht : 0 ≤ t) (hK : L ≤ K) :
    Coefficient p k e t K w i₁ c :=
  ⟨h.full.mono hK,fun hi => (h.centered hi).mono (mul_le_mul_of_nonneg_right hK (abs_nonneg _)),
    fun hi N hn => (h.band hi N hn).mono
      (mul_le_mul_of_nonneg_right hK (perturbed_pos p N e ht).le)⟩

lemma Coefficient.sends (h : Coefficient p k e t L w i₁ c) (hL : 0 < p.L) (hn : 2 ≤ n) :
    sends p n k w (L*i₁.main p n e t) (L*i₁.transient) := by
  cases i₁
  · rw [Kind.main,Kind.transient,mul_one,mul_zero]
    exact direct hL h.full n
  · rw [Kind.main,Kind.transient,mul_one]
    exact separated hL hn h.full (h.band rfl (n/2) (by omega))
  rw [Kind.main,Kind.transient,mul_zero]
  exact constant hL (h.centered rfl) n

lemma Coefficient.zero (h : Coefficient p k e t L w .constant 0) (he : 0 ≤ e) :
    controls p k w (L*e) := by
  simpa only [flat_zero,sub_zero,abs_of_nonneg he] using h.centered rfl

def uniformCoeff (p : Model) (k : ℕ) (φ : Reaction) (R C A L : ℝ) :=
  ∀ {e t b c : ℝ} {r r' : Run} {i : Kind}, PairAt p k R C A e t
      (r.u t) (r.v t) (r'.u t) (r'.v t) → |b| ≤ C → |b| ≤ A →
    onSegment p (r.u t) (r.v t) (r'.u t) (r'.v t) (i.valid φ b c) →
      Coefficient p k e t L (coeff p φ e r r' t) i c

theorem uniform_coefficient (hL : 0 < p.L) (hφ : regularOn φ R) (hC : 0 ≤ C)
    (hc : embedding p*C ≤ R) (k : ℕ) (ha : 0 ≤ A) : ∃ L > (0:ℝ), uniformCoeff p k φ R C A L := by
  obtain ⟨m,hm,hb⟩ := chord_bound hL hφ hC hc k
  obtain ⟨d,hd,hf⟩ := frozen_chord hL hφ hC hc k ha
  obtain ⟨g,hg,hc'⟩ := constant_chord hL hφ hC hc k ha
  let K := max (m*(1+A)) (max d g)
  have hk : 0 < K := (one_pos.trans_le hd).trans_le
    ((le_max_left _ _).trans (le_max_right _ _))
  have hl := cost_pos p k
  refine ⟨cost p k*K,mul_pos hl hk,?_⟩
  intro e t b c r r' i h h₁ h₂ hp
  refine ⟨⟨_,hb h.start h.finish h.first.base h.firstV h.second.base h.secondV,
    mul_le_mul_of_nonneg_left (le_max_left _ _) hl.le⟩,?_,?_⟩
  · rintro rfl
    refine ⟨_,hc' h hp,?_⟩
    rw [mul_assoc (cost p k) K]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _)) hl.le
  rintro rfl N hn
  refine ⟨_,hf h h₁ h₂ hp N hn,?_⟩
  rw [mul_assoc (cost p k) K]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (perturbed_pos _ _ _ h.time).le) hl.le

end FoldExit.Leakage
