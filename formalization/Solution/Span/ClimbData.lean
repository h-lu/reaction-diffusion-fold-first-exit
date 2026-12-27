module

public import Solution.Span.PassageClocks

@[expose] public section

/-! # Outer and inner estimates for a pair that is live up to a given pre-pole phase -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Span
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}

structure Climb (d : FactorsX B₀) (r q : Run) (z : Contact) (M K ε σ δ s T : ℝ) : Prop where
  orbit : ∃ x, Entry h.S h.J h.q₀ 0 ε x z r
  slab : Slab h a ε r q δ s T
  init : Fields p 2 (ux r q δ s) (vx r q δ s) σ
  cut : cutAt z ε M ∈ Icc s T
  outer : IncomingRange d z.T ε σ M
  inner : Core d r K ε σ (cutAt z ε M) T

lemma Climb.join (P : Climb d r q z₀ M K ε σ δ s T) :
    Joined B₀ ε σ r q δ s (cutAt z₀ ε M) (aCore d K ε σ (cutAt z₀ ε M))
      (vCore d K ε σ (cutAt z₀ ε M)) := by
  obtain ⟨x,hx⟩ := P.orbit
  exact P.outer.join hx (P.slab.cut P.cut) (cut_identity z₀ P.slab.eps M).ge P.init K

lemma Climb.before (P : Climb d r q z₀ M K ε σ δ s T) (ht : t ∈ Icc s (cutAt z₀ ε M)) :
    Sustained p r q δ s t (B₀.widthX*(d.cost*σ/root z₀.T ε t)) ∧
      ‖vx r q δ t‖ ≤ (2*Real.exp d.W)*σ := by
  obtain ⟨x,hx⟩ := P.orbit
  exact P.outer.before hx (P.slab.cut P.cut) (cut_identity z₀ P.slab.eps M).ge P.init ht

lemma Climb.global (P : Climb d r q z₀ M K ε σ δ s T) :
    Sustained p r q δ s T (B₀.widthX*(d.core K*σ/η ε)) :=
  (P.inner.joined P.slab P.join P.cut.2).1

def FactorsX.tail (d : FactorsX B₀) (K : ℝ) := B₀.slowX*d.core K*K

lemma Climb.slow_tail (P : Climb d r q z₀ M K ε σ δ s T)
    (ht : t ∈ Icc s (cutAt z₀ ε M))
    (hy : c ∈ Icc t T) :
    ‖vx r q δ c-vx r q δ t‖ ≤ (d.tail K*η ε + 10*d.slowCost*root z₀.T ε t)*σ := by
  have gp := P.inner
  have he := P.slab.eps
  have hs := gp.init
  have hp := eta_positive he
  have hh : 0 ≤ d.tail K := mul_nonneg (mul_pos B₀.slowX_pos (d.core_pos _)).le gp.pos
  obtain ⟨x,hx⟩ := P.orbit
  have hb := P.outer.modulus hx (P.slab.cut P.cut) (cut_identity z₀ he M).ge P.init ht
  rw [add_mul]
  rcases le_total c (cutAt z₀ ε M) with hc|hc
  · have hc' : c ∈ Icc s (cutAt z₀ ε M) := ⟨ht.1.trans hy.1,hc⟩
    have hv := P.outer.modulus hx (P.slab.cut P.cut) (cut_identity z₀ he M).ge P.init hc'
    have hr : root z₀.T ε c ≤ root z₀.T ε t :=
      Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_left hy.1 he.le) _)
    rw [norm_sub_rev] at hv
    refine (norm_sub_le_norm_sub_add_norm_sub _ (vx r q δ (cutAt z₀ ε M)) _).trans
      ((add_le_add (hv.trans (mul_le_mul_of_nonneg_left hr
        (mul_nonneg (by norm_num) (mul_pos d.slowCost_pos hs).le))) hb).trans ?_)
    linarith only [mul_nonneg (mul_nonneg hh hp.le) hs.le]
  have gp' : Core d r K ε σ (cutAt z₀ ε M) c :=
    { gp with span := (mul_le_mul_of_nonneg_left (sub_le_sub hy.2 (le_refl _)) hp.le).trans gp.span
              slope := fun _ hu => gp.slope _ ⟨hu.1,hu.2.trans hy.2⟩ }
  have he' := (gp'.joined (P.slab.cut ⟨ht.1.trans hy.1,hy.2⟩) P.join hc).2
  rw [mul_right_comm _ σ] at he'
  refine (norm_sub_le_norm_sub_add_norm_sub _ (vx r q δ (cutAt z₀ ε M)) _).trans
    (add_le_add he' (hb.trans ?_))
  have := Real.sqrt_nonneg (z₀.T-ε*t)
  unfold root
  linarith only [mul_nonneg (mul_pos d.slowCost_pos hs).le this]

end FoldExit.Span
