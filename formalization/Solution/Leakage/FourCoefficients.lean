module

public import Solution.Leakage.IndexRules

@[expose] public section

/-! # One uniform bound for both columns and both equations -/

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

structure MatrixAt (p : Model) (k : ℕ) (e t L : ℝ) (r r' : Run) (I : Branch) (c d : ℝ) : Prop where
  fu : Coefficient p k e t L (coeff p (dx p.f) e r r' t) I.fu 0
  fv : Coefficient p k e t L (coeff p (dy p.f) e r r' t) I.fv c
  gu : Coefficient p k e t L (coeff p (dx p.g) e r r' t) I.gu 0
  gv : Coefficient p k e t L (coeff p (dy p.g) e r r' t) I.gv d

def dampingTolerance (p : Model) (b : ℝ) :=
  dissipation p b / 2 / cost p (p.h-1)

lemma damping_pos (ip : IncomingParams p) (hb : b ∈ Ioo 0 ip.rp.b_max) :
    0 < dampingTolerance p b := div_pos (half_pos (dissipation_pos ip hb)) (cost_pos _ _)

lemma MatrixAt.slow (h : MatrixAt p k e t L r r' I c d) (he : 0 ≤ e) :
    controls p k (coeff p (dx p.g) e r r' t) (L*I.feedback e) := by
  cases I
  · exact (mul_one L).symm ▸ h.gu.full
  · exact (mul_one L).symm ▸ h.gu.full
  · exact (mul_one L).symm ▸ h.gu.full
  exact h.gu.zero he

lemma MatrixAt.linear (h : MatrixAt p (p.h-1) e t L r r' I c d) (he : 0 ≤ e)
    (hy : LocalPair p b R C A e t (dampingTolerance p b) P r r') :
    LinearBounds p (p.h-1) e t (dissipation p b) L (I.feedback e) r r' :=
  ⟨⟨_,hy.slope,by rw [dampingTolerance,mul_div_cancel₀ _ (cost_pos _ _).ne']⟩,
    h.fv.full,h.slow he,h.gv.full⟩

lemma uniformCoeff.mono (h : uniformCoeff p k φ R C A L) (hl : L ≤ M) :
    uniformCoeff p k φ R C A M :=
  fun h' h₁ h₂ h₃ => (h h' h₁ h₂ h₃).mono h'.time hl

structure MatrixBound (p : Model) (k : ℕ) (R C A L : ℝ) : Prop where
  pos : 0 < L
  fu : uniformCoeff p k (dx p.f) R C A L
  fv : uniformCoeff p k (dy p.f) R C A L
  gu : uniformCoeff p k (dx p.g) R C A L
  gv : uniformCoeff p k (dy p.g) R C A L

lemma MatrixBound.at_pair (h : MatrixBound p k R C A L) (hb : |b| ≤ C) (ha : |b| ≤ A)
    (hy : PairAt p k R C A e t (r.u t) (r.v t) (r'.u t) (r'.v t))
    (hr : onSegment p (r.u t) (r.v t) (r'.u t) (r'.v t) (rules p b I c d)) :
    MatrixAt p k e t L r r' I c d :=
  ⟨h.fu hy hb ha (fun s hs x hx => (hr s hs x hx).1),
    h.fv hy hb ha (fun s hs x hx => (hr s hs x hx).2.1),
    h.gu hy hb ha (fun s hs x hx => (hr s hs x hx).2.2.1),
    h.gv hy hb ha (fun s hs x hx => (hr s hs x hx).2.2.2)⟩

theorem matrix_bound (h : Region ip R) (ha : ip.R_inc ≤ A) (k : ℕ) :
    ∃ L, MatrixBound p k R ip.R_inc A L := by
  have h₁ := ip.hR_inc_pos.le
  have h₂ := h₁.trans ha
  have hu := fun {φ : Reaction} (hf : regularOn φ R) =>
    uniform_coefficient ip.rp.fc.fb.hL hf h₁ h.cover k h₂
  obtain ⟨M,hm,hfu⟩ := hu (h.fast.partial (1,0,0))
  obtain ⟨N,_,hfv⟩ := hu (h.fast.partial (0,1,0))
  obtain ⟨K,_,hgu⟩ := hu (h.slow.partial (1,0,0))
  obtain ⟨J,_,hgv⟩ := hu (h.slow.partial (0,1,0))
  refine ⟨max (max M N) (max K J),hm.trans_le ?_,hfu.mono ?_,hfv.mono ?_,hgu.mono ?_,hgv.mono ?_⟩
  all_goals simp

end FoldExit.Leakage
