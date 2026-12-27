module

public import Solution.LocalFlow.CenterContinuity

@[expose] public section

/-! # Uniform constants for coefficients of two stopped solutions -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.LocalFlow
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

lemma enlarge_fast (h : FastData p k w t C) (ha : C ≤ A) :
    FastData p k w t A := by
  refine ⟨h.base.mono ha,?_,?_⟩
  · intro N hn
    exact (h.tail N hn).mono (mul_le_mul_of_nonneg_right ha
      (add_nonneg (Real.exp_pos _).le (div_nonneg zero_le_one (mu_nonneg _ _))))
  exact fun ht N hn => (h.cap ht N hn).mono
    (mul_le_mul_of_nonneg_right ha (zero_le_one.trans (capCost_one _ _ _)))

def profile (p : Model) (k : ℕ) (R C A e : ℝ) (r : Run) :=
  ∀ t ∈ Icc 0 r.t, Range p R C e (r.u t) (r.v t) ∧
    FastData p k (r.u t) t A ∧ Sob p k (r.v t) A

lemma profile_pair (h : profile p k R C A e r) (h' : profile p k R C A e r')
    (ht : t ∈ Icc 0 (min r.t r'.t)) :
    PairAt p k R C A e t (r.u t) (r.v t) (r'.u t) (r'.v t) := by
  obtain ⟨hu,hv⟩ := le_min_iff.mp ht.2
  obtain ⟨h₁,h₂,h₃⟩ := h _ ⟨ht.1,hu⟩
  obtain ⟨h₄,h₅,h₆⟩ := h' _ ⟨ht.1,hv⟩
  exact ⟨ht.1,h₁,h₄,h₂,h₅,h₃,h₆⟩

theorem profiles (H : IncomingBox ip B m E D S J q₀) (hR : Region ip R)
    (heR : E ≤ R) (hs : smoothBounds p B m E k) :
    ∃ A ≥ ip.R_inc, ∀ n, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E,
      profile p k R ip.R_inc A e (m.run n e x) := by
  obtain ⟨C,_,h⟩ := cutoff_data H hs
  obtain ⟨K,_,hw⟩ := hs.1
  refine ⟨max ip.R_inc (max C K),le_max_left _ _,?_⟩
  intro n x hx e he t ht
  obtain ⟨hu,hv⟩ := (H.entry n x hx e he).small_fields t ht
  exact ⟨⟨hR.cover,by rw [abs_of_pos he.1]; exact he.2.le.trans heR,hu.le,hv.le⟩,
    enlarge_fast (h n x hx e he t ht) ((le_max_left _ _).trans (le_max_right _ _)),
    (hw n x hx e he t ht).fields.slow.mono ((le_max_right _ _).trans (le_max_right _ _))⟩

def coeff (p : Model) (φ : Reaction) (e : ℝ) (r r' : Run) (t : ℝ) :=
  chord p φ e (r.u t) (r.v t) e (r'.u t) (r'.v t)

def dissipation (p : Model) (b : ℝ) := -dx p.f (center p b,b,0)

lemma dissipation_pos (ip : IncomingParams p) (hb : b ∈ Ioo 0 ip.rp.b_max) :
    0 < dissipation p b :=
  neg_pos.mpr (center_slope ip.rp hb).2

structure LocalPair (p : Model) (b R C A e t α : ℝ) (P : ℝ × ℝ → Prop) (r r' : Run) : Prop where
  live : t ≤ min r.t r'.t
  data : PairAt p (p.h-1) R C A e t (r.u t) (r.v t) (r'.u t) (r'.v t)
  scalar : onSegment p (r.u t) (r.v t) (r'.u t) (r'.v t) P
  slope : Sob p (p.h-1) (coeff p (dx p.f) e r r' t - flat (-dissipation p b)) α

end FoldExit.LocalFlow
