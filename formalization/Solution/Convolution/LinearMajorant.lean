module

public import Solution.Convolution.HeatMajorant

@[expose] public section

/-! # Pointwise coefficient estimates for the retained dynamics -/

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

def component (p : Model) (j : ℕ) (u : ℝ → X) (t : ℝ) := ‖lower p j (u t)‖

lemma majorant_norm (hc : ContinuousOn u (Icc 0 T)) (p : Model) (j : ℕ) :
    Majorant T (component p j u) :=
  ⟨((lower p j).continuous.comp_continuousOn hc).norm,fun _ _ => norm_nonneg _⟩

def controls (p : Model) (k : ℕ) (w : X) (L : ℝ) :=
  ∃ A, Sob p k w A ∧ cost p k*A ≤ L

lemma controls.of_sob (h : Sob p k w A) : controls p k w (cost p k*A) := ⟨A,h,le_rfl⟩

lemma controls.mono (h : controls p k w K) (hl : K ≤ L) : controls p k w L :=
  let ⟨A,ha,hb⟩ := h
  ⟨A,ha,hb.trans hl⟩

lemma controls.apply (h : controls p k w L) (hL : 0 < p.L) (hj : j ≤ k+2) (y : X) :
    ‖lower p j (specMul p w y)‖ ≤ L * ‖lower p j y‖ := by
  obtain ⟨A,ha,hb⟩ := h
  exact (product_bound hL ha hj y).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

lemma row_bound (hL : 0 < p.L) (hj : j ≤ k+2) (hw : controls p k w K)
    (hy : controls p k y L) (w' y' : X) :
    ‖lower p j (row p w y w' y')‖ ≤ K*‖lower p j w'‖ + L*‖lower p j y'‖ := by
  rw [row,map_add]
  exact (norm_add_le _ _).trans (add_le_add (hw.apply hL hj _) (hy.apply hL hj _))

structure LinearBounds (p : Model) (k : ℕ) (e t γ L a : ℝ) (r r' : Run) : Prop where
  fu : controls p k (coeff p (dx p.f) e r r' t - flat (-γ)) (γ/2)
  fv : controls p k (coeff p (dy p.f) e r r' t) L
  gu : controls p k (coeff p (dx p.g) e r r' t) (L*a)
  gv : controls p k (coeff p (dy p.g) e r r' t) L

lemma linear_fast (hL : 0 < p.L) (hj : j ≤ k+2) (h : LinearBounds p k e t γ L a r r')
    (n : ℕ) :
    ‖lower p j (linearPart p n p.f e (-γ) r r' t)‖ ≤
      γ/2*component p j (errU n r r') t + L*component p j (errV n r r') t :=
  row_bound hL hj h.fu h.fv _ _

lemma linear_slow (hL : 0 < p.L) (hj : j ≤ k+2) (h : LinearBounds p k e t γ L a r r')
    (n : ℕ) :
    ‖lower p j (linearPart p n p.g e 0 r r' t)‖ ≤
      L*(a*component p j (errU n r r') t + component p j (errV n r r') t) := by
  rw [linearPart,flat_zero,sub_zero,mul_add,← mul_assoc]
  exact row_bound hL hj h.gu h.gv _ _

lemma heat_projection (ht : 0 ≤ t) (p : Model) (j n : ℕ) (w y : X) :
    ‖lower p j (heat p t (proj n (w+y)))‖ ≤
      ‖lower p j w‖ + ‖lower p j (heat p t (proj n y))‖ := by
  rw [← projCLM_eq_proj,map_add,← heatCLM_eq_heat _ _ ht,map_add,map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [heatCLM_eq_heat,projCLM_eq_proj,lower_heat _ _ ht]
    exact (norm_heat_le p ht _).trans (by rw [lower_proj]; exact norm_proj_le _ _)
  rw [heatCLM_eq_heat,projCLM_eq_proj]

end FoldExit.Convolution
