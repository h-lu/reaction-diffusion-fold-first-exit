module

public import Solution.Recovery.RecoveryInduction

@[expose] public section

/-! # Arbitrary polynomial accuracy of both omitted fields after a positive slow time -/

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

def atDistance (p : Model) (k : ℕ) (r r' : Run) (t C : ℝ) :=
  Fields p k (r'.u t - r.u t) (r'.v t - r.v t) C

lemma atDistance.mono (h : atDistance p k r r' t C) (hc : C ≤ A) :
    atDistance p k r r' t A := Fields.mono h hc

lemma atDistance.of_zero (h : errSize p n 0 r r' t ≤ A) (hd : omittedSize n r' t ≤ C) :
    atDistance p 0 r r' t (A+C) := by
  simp only [errSize,Convolution.component,lower_zero] at h
  unfold omittedSize at hd
  unfold atDistance
  rw [split_u n,split_v n]
  exact ⟨sob_zero.mpr ((norm_add_le _ _).trans (add_le_add
    ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hd))),
    sob_zero.mpr ((norm_add_le _ _).trans (add_le_add
    ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hd)))⟩

lemma positive_fields (h : smoothBounds p B m E k) (ha : a ∈ Ioc (0:ℝ) 1) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ n, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E,
      let r := m.run n e x
      ∀ t ∈ Icc 0 r.t, a ≤ e*t → Fields p j (r.u t) (r.v t) C := by
  obtain ⟨C,hc,hb⟩ := h.2 j
  have := zero_lt_one.trans_le (factor_one ha)
  refine ⟨C*factor a^j,by positivity,?_⟩
  intro n x hx e he r t ht hat
  have hy := (hb n x hx e he a ha t ht hat).fields
  exact ⟨hy.fast.drop (Nat.le_add_left _ _),hy.slow.drop (Nat.le_add_left _ _)⟩

lemma positive_tail (h : smoothBounds p B m E k) (ha : a ∈ Ioc (0:ℝ) 1) (j l : ℕ) :
    ∃ C > (0:ℝ), ∀ n, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E,
      let r := m.run 0 e x
      ∀ t ∈ Icc 0 r.t, a ≤ e*t →
        Fields p j (high n (r.u t)) (high n (r.v t)) (C/q p n^l) := by
  obtain ⟨C,hc,hb⟩ := positive_fields h ha (j+2*l)
  refine ⟨C,hc,?_⟩
  intro n x hx e he r t ht hat
  have hy := hb 0 x hx e he t ht hat
  exact ⟨gain_tail hy.fast n,gain_tail hy.slow n⟩

lemma positive_omitted (h : smoothBounds p B m E k) (hθ : θ ∈ Ioc (0:ℝ) 1) (l : ℕ) :
    ∃ C > (0:ℝ), ∀ n, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E,
      let r := m.run 0 e x
      ∀ T, e*T = θ → T ≤ r.t → ∀ t ∈ Icc (T/4) T, omittedSize n r t ≤ C/q p n^l := by
  have hθ' : θ/4 ∈ Ioc (0:ℝ) 1 := ⟨by have := hθ.1; positivity,by linarith only [hθ.2]⟩
  obtain ⟨C,hc,hb⟩ := positive_tail h hθ' 0 l
  refine ⟨C+C,by positivity,?_⟩
  intro n x hx e he r T hT hT' t ht
  have hp := pos_of_mul_pos_right (hT.symm ▸ hθ.1 : 0 < e*T) he.1.le
  have hy := hb n x hx e he t ⟨(by positivity : (0:ℝ) ≤ T/4).trans ht.1,ht.2.trans hT'⟩
    (by linarith only [hT,mul_le_mul_of_nonneg_left ht.1 he.1.le])
  rw [add_div]
  exact add_le_add hy.fast.norm hy.slow.norm

def amplitude (p : Model) (n l : ℕ) (e : ℝ) (I : Branch) (C : ℝ) :=
  C*entryRate p n e I + 1/q p n^l

lemma amplitude_pos (hc : 0 ≤ C) (p : Model) (n l : ℕ) (he : 0 < e) (I : Branch) :
    0 < amplitude p n l e I C := by
  have := q_pos p n
  have := entryRate_pos p n he I
  unfold amplitude
  positivity

lemma amplitude_tail (hc : 0 ≤ C) (p : Model) (n l : ℕ) (he : 0 < e) (I : Branch)
    (hK : 0 ≤ K) : K/q p n^l ≤ K*amplitude p n l e I C := by
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (mul_nonneg hc (entryRate_pos p n he I).le)) hK

end FoldExit.Recovery
