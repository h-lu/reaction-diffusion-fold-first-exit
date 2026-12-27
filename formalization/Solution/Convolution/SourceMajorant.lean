module

public import Solution.Convolution.LinearMajorant

@[expose] public section

/-! # From the two exact mild equations to the scalar comparison system -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Convolution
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

def feeds (p : Model) (n j : ℕ) (φ : Reaction) (e t M f g : ℝ) (r r' : Run) :=
  ∀ τ ≥ (0:ℝ), ‖lower p j (heat p τ (proj n (omitted p n φ e r r' t)))‖ ≤
    f + Real.exp (-M*τ)*g

structure Remainders (p : Model) (n j : ℕ) (e T M : ℝ) (r r' : Run)
    (F F₁ G G₁ : ℝ → ℝ) : Prop where
  f : Majorant T F
  f₁ : Majorant T F₁
  g : Majorant T G
  g₁ : Majorant T G₁
  fast : ∀ t ∈ Icc 0 T, feeds p n j p.f e t M (F t) (F₁ t) r r'
  slow : ∀ t ∈ Icc 0 T, feeds p n j p.g e t M (G t) (G₁ t) r r'

structure Stable (p : Model) (n k : ℕ) (e T γ L a : ℝ) (r r' : Run) : Prop where
  length : 0 ≤ T
  hL : 0 < p.L
  shift : 0 < γ
  lip : 0 ≤ L
  feedback : a ∈ Icc (0:ℝ) 1
  diff : Difference p n e T r r'
  bounds : ∀ t ∈ Icc 0 T, LinearBounds p k e t γ L a r r'
  fast : ∀ t ∈ Icc 0 T, driftU p n e r r' t - (-γ) • errU n r r' t =
    proj n (linearPart p n p.f e (-γ) r r' t + omitted p n p.f e r r' t)
  slow : ∀ t ∈ Icc 0 T, driftV p n e r r' t =
    proj n (Q (linearPart p n p.g e 0 r r' t + omitted p n p.g e r r' t))

lemma Stable.fast_ineq (h : Stable p n k e T γ L a r r') (hj : j ≤ k+2)
    (hR : Remainders p n j e T M r r' F F₁ G G₁) (hs : s ∈ Icc 0 T) (ht : 0 ≤ t) :
    ‖lower p j (heat p t (driftU p n e r r' s - (-γ) • errU n r r' s))‖ ≤
      γ/2*component p j (errU n r r') s + L*component p j (errV n r r') s + F s +
      Real.exp (-M*t)*F₁ s := by
  rw [h.fast s hs,add_assoc _ (F s)]
  exact (heat_projection ht _ _ _ _ _).trans (add_le_add (linear_fast h.hL hj (h.bounds _ hs) _)
    (hR.fast s hs t ht))

lemma Stable.slow_ineq (h : Stable p n k e T γ L a r r') (hj : j ≤ k+2)
    (hR : Remainders p n j e T M r r' F F₁ G G₁) (hs : s ∈ Icc 0 T) (ht : 0 ≤ t) :
    ‖lower p j (heat p t (driftV p n e r r' s))‖ ≤
      L*(a*component p j (errU n r r') s + component p j (errV n r r') s) + G s +
      Real.exp (-M*t)*G₁ s := by
  rw [h.slow s hs,← Q_project,heat_Q_comm _ ht,lower_Q,add_assoc _ (G s)]
  exact (norm_Q_le _).trans ((heat_projection ht _ _ _ _ _).trans
    (add_le_add (linear_slow h.hL hj (h.bounds _ hs) _) (hR.slow s hs t ht)))

theorem Stable.coupled (h : Stable p n k e T γ L a r r') (hj : j ≤ k+2) (hm : 0 < M)
    (hR : Remainders p n j e T M r r' F F₁ G G₁) :
    Coupled T e γ L a M (component p j (errU n r r')) (component p j (errV n r r')) F F₁ G G₁ := by
  have hu := majorant_norm h.diff.fast.2.1 p j
  have hv := majorant_norm h.diff.slow.2.1 p j
  have he := h.diff.pos.le
  refine ⟨h.length,h.diff.pos,h.shift,h.lip,h.feedback,hm,hu,hv,
    hR.f,hR.f₁,hR.g,hR.g₁,?_,?_⟩
  · intro t ht
    exact fast_volterra ht h.shift.le h.diff.fast h.diff.contF
      (((hu.left (half_pos h.shift).le).plus (hv.left h.lip)).plus hR.f) hR.f₁
      (fun s hs => h.fast_ineq hj hR ⟨hs.1,hs.2.trans ht.2⟩ (sub_nonneg.mpr hs.2))
  intro t ht
  exact slow_volterra ht he h.diff.slow ((((hu.left h.feedback.1).plus hv).left h.lip).plus hR.g)
    hR.g₁ (fun s hs => h.slow_ineq hj hR ⟨hs.1,hs.2.trans ht.2⟩
      (mul_nonneg he (sub_nonneg.mpr hs.2)))

end FoldExit.Convolution
