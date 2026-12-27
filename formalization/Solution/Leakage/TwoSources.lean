module

public import Solution.Leakage.ResponseType

@[expose] public section

/-! # Bounds for the retained forcing from both omitted profiles -/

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

def mainTerm (p : Model) (n : ℕ) (i₁ i₂ : Kind) (e t : ℝ) :=
  i₁.main p n e t * fastWeight p n 2 e t + i₂.main p n e t * decay p n 2 (e*t)

def bandTerm (p : Model) (n : ℕ) (i₁ i₂ : Kind) (e t : ℝ) :=
  i₁.transient * fastWeight p n 2 e t + i₂.transient * decay p n 2 (e*t)

lemma weak_sum (ht : 0 ≤ t) (p : Model) (n k : ℕ) (w y : X) :
    weak p k (heat p t (proj n (w+y))) ≤
      weak p k (heat p t (proj n w)) + weak p k (heat p t (proj n y)) := by
  rw [← projCLM_eq_proj,map_add,← heatCLM_eq_heat _ _ ht,map_add,
    ← projCLM_eq_proj,← projCLM_eq_proj,← heatCLM_eq_heat _ _ ht,← heatCLM_eq_heat _ _ ht]
  exact weak_add _ _ _ _

lemma sends_pair (hL : 0 < p.L) (hn : 2 ≤ n) (h : Decayed p n 0 k 2 r' e t C)
    (hx : Coefficient p k e t L (coeff p (dx φ) e r r' t) i₁ a)
    (hy : Coefficient p k e t L (coeff p (dy φ) e r r' t) i₂ b) :
    feeds p n (k+2) φ e t (μ p (n/2))
      (L*(weight p n k*C) * mainTerm p n i₁ i₂ e t)
      (L*(weight p n k*C) * bandTerm p n i₁ i₂ e t) r r' := by
  intro τ hτ
  have h₁ := hx.sends hL hn h.fast τ hτ
  have h₂ := hy.sends hL hn h.all.slow τ hτ
  unfold omitted row
  exact (weak_sum hτ p n k _ _).trans ((add_le_add h₁ h₂).trans_eq (by
    unfold mainTerm bandTerm
    ring))

lemma majorant_decay (p : Model) (n l : ℕ) (he : 0 ≤ e) (T : ℝ) :
    Majorant T (fun t => decay p n l (e*t)) := by
  have h (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < 1+μ p n*(e*t) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mu_nonneg p n) (mul_nonneg he ht.1))
  exact ⟨(ContinuousOn.inv₀ (by fun_prop : ContinuousOn (fun t => 1+μ p n*(e*t)) (Icc 0 T))
    (fun t ht => (h t ht).ne')).pow _,fun t ht => (decay_pos _ _ _ (mul_nonneg he ht.1)).le⟩

lemma majorant_fast (p : Model) (n : ℕ) (he : 0 ≤ e) (T : ℝ) :
    Majorant T (fastWeight p n 2 e) := by
  have h := majorant_decay p n 2 he T
  exact ⟨(show Continuous (fun t => Real.exp (-μ p n*(t/2))) by fun_prop).continuousOn.add
    (h.cont.div_const _),fun t ht =>
    add_nonneg (Real.exp_pos _).le (div_nonneg (h.nn t ht) (mu_nonneg _ _))⟩

lemma Kind.majorant (i : Kind) (p : Model) (n : ℕ) (e T : ℝ) :
    Majorant T (i.main p n e) := by
  refine ⟨?_,fun _ ht => i.positive _ _ _ ht.1⟩
  cases i
  · exact continuousOn_const
  · have h := majorant_decay p (n/2) 2 (e:=1) zero_le_one T
    simp only [one_mul] at h
    exact (h.cont.add continuousOn_const).add continuousOn_const
  exact continuousOn_const

lemma majorant_main (p : Model) (n : ℕ) (i₁ i₂ : Kind) (he : 0 ≤ e) (T : ℝ) :
    Majorant T (mainTerm p n i₁ i₂ e) :=
  ((i₁.majorant p n e T).times (majorant_fast p n he T)).plus
    ((i₂.majorant p n e T).times (majorant_decay p n 2 he T))

lemma majorant_band (p : Model) (n : ℕ) (i₁ i₂ : Kind) (he : 0 ≤ e) (T : ℝ) :
    Majorant T (bandTerm p n i₁ i₂ e) :=
  ((majorant_fast p n he T).left i₁.nn).plus ((majorant_decay p n 2 he T).left i₂.nn)

end FoldExit.Leakage
