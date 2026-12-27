module

public import Solution.Leakage.ColumnMass

@[expose] public section

/-! # The entire integrated forcing at the four local indices -/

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

def rowMass (p : Model) (n : ℕ) (e T : ℝ) (i₁ i₂ : Kind) :=
  column p n e T i₁ (fastWeight p n 2 e) + column p n e T i₂ (slowWeight p n e)

def matrixMass (p : Model) (n : ℕ) (e T : ℝ) (I : Branch) :=
  I.feedback e * rowMass p n e T I.fu I.fv + rowMass p n e T I.gu I.gv

lemma row_identity (ht : 0 ≤ T) (he : 0 ≤ e) (p : Model) (n k : ℕ) (L C : ℝ) (i₁ i₂ : Kind) :
    mass e T (source p n k e L C i₁ i₂) + mass e T (transient p n k e L C i₁ i₂)/μ p (n/2) =
    L*(weight p n k*C)*rowMass p n e T i₁ i₂ := by
  have h₁ := majorant_fast p n he T
  have h₂ := majorant_decay p n 2 he T
  unfold source transient mainTerm bandTerm rowMass column slowWeight
  rw [mass_left,mass_left,mass_add _ ht ((i₁.majorant p n e T).times h₁)
    ((i₂.majorant p n e T).times h₂),mass_add _ ht (h₁.left i₁.nn) (h₂.left i₂.nn),
    mass_left,mass_left]
  ring

def inputMass (p : Model) (n k : ℕ) (e T L C : ℝ) (I : Branch) :=
  forcingMass e T (I.feedback e) (μ p (n/2))
    (source p n k e L C I.fu I.fv) (transient p n k e L C I.fu I.fv)
    (source p n k e L C I.gu I.gv) (transient p n k e L C I.gu I.gv)

lemma matrix_identity (ht : 0 ≤ T) (he : 0 ≤ e) (p : Model) (n k : ℕ) (L C : ℝ) (I : Branch) :
    inputMass p n k e T L C I = L*(weight p n k*C)*matrixMass p n e T I := by
  rw [inputMass,forcingMass,← mul_add,add_assoc,row_identity ht he,row_identity ht he,
    matrixMass]
  ring

def profileRate (p : Model) (n : ℕ) (e : ℝ) (I : Branch) :=
  (match I with
    | .vv => gap p n
    | .uv => gap p n^2
    | .uu => gap p n^3
    | .affine => 0) + e*gap p n

lemma matrix_rate (h : Large p n) (ht : 0 ≤ T) (he : e ∈ Ioc (0:ℝ) 1) (I : Branch) :
    matrixMass p n e T I ≤ 400*profileRate p n e I := by
  have hq := gap_pos p n
  have hg := mul_pos he.1 hq
  have hu := mass_fast_simple h he ht
  have hv := mass_slow h he.1 ht
  have hw := mass_fast h he.1 ht
  have hx := column_fast_u h he ht
  have hy := column_fast_v h he.1 ht
  cases I <;> simp only [matrixMass,Branch.feedback,Branch.gu,Branch.gv,Branch.fu,Branch.fv,
    rowMass,column_general,column_constant _ _ he.1.le,profileRate,one_mul,zero_add]
  · linarith only [hu,hv,hq,hg]
  · linarith only [hw,hy,hg,sq_nonneg (gap p n)]
  · linarith only [hx,mul_le_mul_of_nonneg_left hv he.1.le,hg,pow_pos hq 3]
  linarith only [mul_le_mul_of_nonneg_left hu he.1.le,mul_le_mul_of_nonneg_left hv he.1.le,hg]

end FoldExit.Leakage
