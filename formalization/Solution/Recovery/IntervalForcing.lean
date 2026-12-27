module

public import Solution.Recovery.DelayedSup

@[expose] public section

/-! # Forcing estimates on every lower rung of the Sobolev scale -/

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

def excess (p : Model) (n j : ℕ) (r : Run) (t : ℝ) :=
  component p j (fun s => high n (r.u s)) t + component p j (fun s => high n (r.v s)) t

def errSize (p : Model) (n j : ℕ) (r r' : Run) (t : ℝ) :=
  component p j (errU n r r') t + component p j (errV n r r') t

lemma omitted_bound (hL : 0 < p.L) (hj : j ≤ k+2)
    (hx : controls p k (coeff p (dx φ) e r r' t) L)
    (hy : controls p k (coeff p (dy φ) e r r' t) L) (n : ℕ) :
    ‖lower p j (omitted p n φ e r r' t)‖ ≤ L*excess p n j r' t := by
  rw [excess,mul_add]
  exact row_bound hL hj hx hy _ _

lemma projection_norm (p : Model) (j n : ℕ) (w y : X) :
    ‖lower p j (proj n (w+y))‖ ≤ ‖lower p j w‖ + ‖lower p j y‖ := by
  rw [lower_proj,map_add]
  exact (norm_proj_le _ _).trans (norm_add_le _ _)

lemma shifted_bound (h : Stable p n k e T γ L a r r') (hj : j ≤ k+2)
    (hm : MatrixAt p k e t L r r' I c d) (ht : t ∈ Icc 0 T)
    (hd : excess p n j r' t ≤ δ) :
    ‖lower p j (driftU p n e r r' t) - (-γ) • lower p j (errU n r r' t)‖ ≤
      γ/2 * component p j (errU n r r') t + L*component p j (errV n r r') t + L*δ := by
  rw [← map_smul,← map_sub,h.fast t ht]
  exact (projection_norm p j n _ _).trans
    (add_le_add (linear_fast h.hL hj (h.bounds t ht) _)
      ((omitted_bound h.hL hj hm.fu.full hm.fv.full _).trans (mul_le_mul_of_nonneg_left hd h.lip)))

lemma slow_bound (h : Stable p n k e T γ L a r r') (hj : j ≤ k+2)
    (hm : MatrixAt p k e t L r r' I c d) (ht : t ∈ Icc 0 T)
    (hd : excess p n j r' t ≤ δ) :
    ‖lower p j (e • driftV p n e r r' t)‖ ≤
      e*(L*(a*component p j (errU n r r') t + component p j (errV n r r') t) + L*δ) := by
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos h.diff.pos,h.slow t ht,← Q_project,lower_Q]
  refine mul_le_mul_of_nonneg_left ((norm_Q_le _).trans ((projection_norm p j n _ _).trans ?_))
    h.diff.pos.le
  exact add_le_add (linear_slow h.hL hj (h.bounds t ht) _)
    ((omitted_bound h.hL hj hm.gu.full hm.gv.full _).trans (mul_le_mul_of_nonneg_left hd h.lip))

lemma feedback_lower (I : Branch) (he : e ≤ 1) : e ≤ I.feedback e := by
  cases I <;> first | exact he | exact le_rfl

end FoldExit.Recovery
