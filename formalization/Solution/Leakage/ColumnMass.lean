module

public import Solution.Leakage.TwoMasses

@[expose] public section

/-! # Time integration of one column of the multiplier matrix -/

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

def column (p : Model) (n : ℕ) (e T : ℝ) (i : Kind) (F : ℝ → ℝ) :=
  mass e T (fun t => i.main p n e t*F t) + i.transient*mass e T F/μ p (n/2)

lemma column_general (p : Model) (n : ℕ) (e T : ℝ) (F : ℝ → ℝ) :
    column p n e T .general F = mass e T F := by
  simp [column,Kind.main,Kind.transient]

lemma column_constant (p : Model) (n : ℕ) (he : 0 ≤ e) (T : ℝ) (F : ℝ → ℝ) :
    column p n e T .constant F = e * mass e T F := by
  simp [column,Kind.main,Kind.transient,mass_left,abs_of_nonneg he]

lemma column_fast (h : Large p n) (he : 0 < e) (ht : 0 ≤ T)
    (hf : Majorant T F) (hb : ∀ t ∈ Icc 0 T, F t ≤ 2) :
    column p n e T .fast F ≤ 36*(e*gap p n) + (36*gap p n+e)*mass e T F := by
  have hd : Majorant T (decay p (n/2) 2) := by
    have hd := majorant_decay p (n/2) 2 (e:=1) zero_le_one T
    simp only [one_mul] at hd
    exact hd
  have hp := one_div_pos.mpr h.half
  have hh : 0 ≤ 1/μ p (n/2)+e := (add_pos hp he).le
  have hl := mass_mono he.le ht ((Kind.fast.majorant p n e T).times hf)
    ((hd.left (by norm_num : (0:ℝ) ≤ 2)).plus (hf.left hh)) (fun t ht' => by
      rw [Kind.main,perturbed,multWeight,abs_of_pos he]
      linarith only [mul_le_mul_of_nonneg_left (hb t ht') (hd.nn t ht')])
  rw [mass_add _ ht (hd.left (by norm_num : (0:ℝ) ≤ 2)) (hf.left hh),mass_left,mass_left] at hl
  rw [column,Kind.transient,one_mul,div_eq_mul_one_div]
  linarith only [hl,mass_short h he ht,mul_le_mul_of_nonneg_right h.invHalf (mass_nn he.le ht hf)]

lemma column_fast_u (h : Large p n) (he : e ∈ Ioc (0:ℝ) 1) (ht : 0 ≤ T) :
    column p n e T .fast (fastWeight p n 2 e) ≤ 188*(e*gap p n) + 144*gap p n^3 := by
  have hq := (gap_pos p n).le
  refine (column_fast h he.1 ht (majorant_fast _ _ he.1.le _)
    (fun _ hs => fast_two h he.1.le hs.1)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (mass_fast h he.1 ht) hq,
    mul_le_mul_of_nonneg_left (mass_fast_simple h he ht) he.1.le,
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hq (gap_one p n)) he.1.le]

lemma column_fast_v (h : Large p n) (he : 0 < e) (ht : 0 ≤ T) :
    column p n e T .fast (slowWeight p n e) ≤ 38*(e*gap p n) + 72*gap p n^2 := by
  have hq := gap_pos p n
  have hs : Majorant T (slowWeight p n e) := majorant_decay _ _ _ he.le _
  refine (column_fast h he ht hs (fun _ hx =>
    (decay_le _ _ _ (mul_nonneg he.le hx.1)).trans (by norm_num))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (mass_slow h he ht)
    (by positivity : 0 ≤ 36*gap p n+e)]

end FoldExit.Leakage
