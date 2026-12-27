module

public import Solution.Span.SlowModulus

public section

/-! # The slow variation changes by order η on the inner time interval -/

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
  {u v w z u₀ v₀ u' v' : X} {U V f g : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}

lemma Core.joined (g : Core d r K ε σ c T) (P : Slab h a ε r q δ s T)
    (Q : Joined B₀ ε σ r q δ s c (aCore d K ε σ c) (vCore d K ε σ c)) (hc : c ≤ T) :
    Sustained p r q δ s T (B₀.widthX*(d.core K*σ/η ε)) ∧
      ‖vx r q δ T-vx r q δ c‖ ≤ (B₀.slowX*d.core K*K)*σ*η ε := by
  have ht := right_mem_Icc.mpr hc
  have hp := eta_positive g.eps
  have h₀ := (Q.compare g.fence P ht).2.2.mono
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (g.weight ht).2 hp.le) B₀.widthX_pos.le)
  refine ⟨h₀,(P.move g.small.1 h₀ (right_mem_Icc.mpr P.order) Q.left hc).trans ?_⟩
  have hh := mul_le_mul_of_nonneg_right g.span
    (mul_pos (mul_pos (mul_pos B₀.slowX_pos (d.core_pos K)) g.init) hp).le
  refine le_trans (le_of_eq ?_) (hh.trans_eq (by ring))
  unfold Bounds.slowX
  have he := eta_cube g.eps
  field_simp
  linear_combination - (B₀.L*B₀.widthX*d.core K*σ*(T-c))*he

lemma IncomingRange.before (g : IncomingRange d z₀.T ε σ M)
    (Q : Entry h.S h.J h.q₀ 0 ε x z₀ r) (P : Slab h a ε r q δ s T)
    (hr : M*η ε^2 ≤ z₀.T-ε*T) (hd : Fields p 2 (ux r q δ s) (vx r q δ s) σ)
    (ht : t ∈ Icc s T) :
    Sustained p r q δ s t (B₀.widthX*(d.cost*σ/root z₀.T ε t)) ∧
    ‖vx r q δ t‖ ≤ (2*Real.exp d.W)*σ := by
  have hi := g.range Q (P.first _ ht).clock.1
    (hr.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 P.eps.le) _))
  have hh := (g.fence Q P hr).compare P hd ht
  exact ⟨hh.2.2.mono (mul_le_mul_of_nonneg_left hi.aSize B₀.widthX_pos.le),
    hh.2.1.trans hi.vSize.2⟩

end FoldExit.Span
