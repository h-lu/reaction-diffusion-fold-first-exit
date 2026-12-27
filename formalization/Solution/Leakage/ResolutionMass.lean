module

public import Solution.Leakage.MatrixMass

@[expose] public section

/-! # Identification with the frozen resolution scale -/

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

def entryRate (p : Model) (n : ℕ) (e : ℝ) (I : Branch) :=
  match I.idx with
  | some j => resolution p n j e
  | none => e / q p n ^ (p.h+1)

lemma entryRate_pos (p : Model) (n : ℕ) (he : 0 < e) (I : Branch) :
    0 < entryRate p n e I := by
  unfold entryRate
  have := q_pos p n
  split
  · unfold resolution rate
    positivity
  positivity

lemma entryRate_eq (h : I.idx = some i) (p : Model) (n : ℕ) (e : ℝ) :
    entryRate p n e I = resolution p n i e := by rw [entryRate,h]

lemma entryRate_affine (h : I.idx = none) (p : Model) (n : ℕ) (e : ℝ) :
    entryRate p n e I = e / q p n^(p.h+1) := by rw [entryRate,h]

lemma profile_identity (hh : 1 ≤ p.h) (n : ℕ) (e : ℝ) (I : Branch) :
    weight p n (p.h-1) * profileRate p n e I = entryRate p n e I := by
  rw [weight,Nat.sub_add_cancel hh]
  cases I <;> simp only [profileRate,gap,entryRate,Branch.idx,resolution,rate,
    pow_add,div_eq_mul_inv,mul_inv,inv_pow] <;> ring

lemma mass_resolution (hh : 1 ≤ p.h) (h : Large p n) (ht : 0 ≤ T)
    (he : e ∈ Ioc (0:ℝ) 1) (hl : 0 ≤ L) (hc : 0 ≤ C) (I : Branch) :
    inputMass p n (p.h-1) e T L C I ≤ 400*L*C*entryRate p n e I := by
  rw [matrix_identity ht he.1.le,← profile_identity hh]
  have := weight_pos p n (p.h-1)
  exact (mul_le_mul_of_nonneg_left (matrix_rate h ht he I)
    (by positivity : 0 ≤ L*(weight p n (p.h-1)*C))).trans_eq (by ring)

def restartCost (γ L θ : ℝ) := (4*(3*coupling γ L+2)/θ)*(400*L)

lemma restartCost_pos (hγ : 0 < γ) (hl : 0 < L) (hθ : 0 < θ) :
    0 < restartCost γ L θ := by
  unfold restartCost coupling
  positivity

def weightedError (p : Model) (n : ℕ) (e : ℝ) (I : Branch) (r r' : Run) (s : ℝ) :=
  I.feedback e * weak p (p.h-1) (errU n r r' s) + weak p (p.h-1) (errV n r r' s)

theorem compared.restart (h : compared p B m n e T L I c d x) (hn : Large p n)
    (hh : 1 ≤ p.h) (hx : x ∈ U ∩ ball p B) (he : e ∈ Ioo 0 E) (he₁ : e ≤ 1)
    (hc : 0 ≤ C) (ht : tailEstimate p B m E U (p.h-1) 2 n C) (hT : 0 < T) (hT' : e*T ≤ 1)
    (hs : e*T*L*(coupling (dissipation p B.b) L+1) ≤ 1/2) :
    ∃ s ∈ Icc (T/4) (T/2),
      weightedError p n e I (m.run n e x) (m.run 0 e x) s ≤
      restartCost (dissipation p B.b) L (e*T)*C*entryRate p n e I := by
  obtain ⟨s,hs',hb⟩ := simultaneous_time (h.coupled hn.two hx he hc ht) hT hT' hs
  have hγ := h.1.shift
  have hl := h.1.lip
  have he' := he.1
  refine ⟨s,hs',hb.trans ?_⟩
  have hk : 0 ≤ coupling (dissipation p B.b) L := by unfold coupling; positivity
  refine (mul_le_mul_of_nonneg_left (mass_resolution hh hn hT.le ⟨he.1,he₁⟩ hl hc I)
    (by positivity : 0 ≤ 4*(3*coupling (dissipation p B.b) L+2)/(e*T))).trans_eq ?_
  unfold restartCost
  ring

end FoldExit.Leakage
