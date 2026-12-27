module

public import Solution.Leakage.MassScales

public section

/-! # Separate gains from fast and slow diffusion -/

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

lemma mass_slow (h : Large p n) (he : 0 < e) (ht : 0 ≤ T) :
    mass e T (slowWeight p n e) ≤ 2*gap p n :=
  (mass_decay (one_pos.trans_le h.full) he ht).trans h.inv

lemma mass_fast (h : Large p n) (he : 0 < e) (ht : 0 ≤ T) :
    mass e T (fastWeight p n 2 e) ≤ 4*(e*gap p n+gap p n^2) := by
  have hm := one_pos.trans_le h.full
  let f := fun t => Real.exp (-μ p n*(t/2))
  have hf : Majorant T f := ⟨by unfold f; fun_prop,fun _ _ => (Real.exp_pos _).le⟩
  have hs : Majorant T (slowWeight p n e) := majorant_decay _ _ _ he.le _
  have hx : fastWeight p n 2 e = fun t => f t + (1/μ p n)*slowWeight p n e t := by
    funext t
    rw [fastWeight,slowWeight]
    unfold f
    ring
  have hp : 0 ≤ 1/μ p n := by positivity
  rw [hx,mass_add _ ht hf (hs.left hp),mass_left]
  refine (add_le_add ((mass_free hm he.le T).trans (mul_le_mul_of_nonneg_left h.inv
    (by positivity : 0 ≤ 2*e))) (mul_le_mul h.inv (mass_slow h he ht) (mass_nn he.le ht hs)
      (hp.trans h.inv))).trans_eq ?_
  ring

lemma mass_fast_simple (h : Large p n) (he : e ∈ Ioc (0:ℝ) 1) (ht : 0 ≤ T) :
    mass e T (fastWeight p n 2 e) ≤ 8*gap p n := by
  have hg := (gap_pos p n).le
  refine (mass_fast h he.1 ht).trans ?_
  linarith only [mul_le_of_le_one_left hg he.2,mul_le_of_le_one_right hg (gap_one p n)]

lemma fast_two (h : Large p n) (he : 0 ≤ e) (ht : 0 ≤ t) :
    fastWeight p n 2 e t ≤ 2 := by
  have hu := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mu_nonneg p n)) (div_nonneg ht two_pos.le))
  have hv := div_le_one_of_le₀ ((decay_le p n 2 (mul_nonneg he ht)).trans h.full) (mu_nonneg _ _)
  rw [fastWeight]
  linarith only [hu,hv]

lemma mass_short (h : Large p n) (he : 0 < e) (ht : 0 ≤ T) :
    mass e T (decay p (n/2) 2) ≤ 18*(e*gap p n) := by
  have hh := (mass_decay h.half one_pos ht).trans h.invHalf
  unfold slowWeight mass at hh
  simp only [one_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh he.le).trans_eq (by ring)

end FoldExit.Leakage
