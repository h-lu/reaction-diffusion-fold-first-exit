module

public import Solution.Span.CoreWeights

public section

/-! # Inner comparison and initial dominance at the outer to inner transition -/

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

lemma vCore_rate (d : FactorsX B₀) (K ε σ c t : ℝ) :
    HasDerivAt (vCore d K ε σ c) (d.growth K*η ε*vCore d K ε σ c t) t :=
  ((((((hasDerivAt_id' t).sub_const c).const_mul (η ε)).const_mul (d.growth K)).exp).const_mul
    ((d.cost+1)*σ)).congr_deriv (by unfold vCore; ring)

lemma Core.fence (g : Core d r K ε σ c T) :
    Fence B₀ ε σ r c T (aCore d K ε σ c) (vCore d K ε σ c) := by
  have hp := eta_positive g.eps
  refine ⟨g.small,g.monotone.monotoneOn _,fun _ ht => g.room ht,?_,?_⟩
  · intro t ht
    refine ⟨_,vCore_rate _ _ _ _ _ _,?_⟩
    have hv := g.init.trans (g.weight ht).1
    have h₀ : B₀.slowX < d.growth K := by
      have hh := le_mul_of_one_le_right B₀.slowX_pos.le d.one
      unfold FactorsX.growth
      linarith only [hh,g.pos,B₀.meanX_pos]
    have hx := mul_lt_mul_of_pos_right
      ((mul_le_of_le_one_right B₀.slowX_pos.le g.unit).trans_lt h₀) (mul_pos hp hv)
    unfold aCore
    rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ hp]
    have hh := congrArg (fun y => y*(B₀.slowX*vCore d K ε σ c t)) (eta_cube g.eps)
    linarith only [mul_lt_mul_of_pos_right hx hp,hh]
  intro t ht
  have hv := g.init.trans (g.weight ht).1
  have hd := mul_le_mul_of_nonneg_right (g.slope t ht) (div_pos hv hp).le
  rw [mul_assoc K,mul_div_cancel₀ _ hp.ne'] at hd
  have hh : K+B₀.meanX < d.growth K := by
    unfold FactorsX.growth
    linarith only [mul_pos B₀.slowX_pos d.pos]
  refine ⟨d.growth K*vCore d K ε σ c t,
    ((vCore_rate d K ε σ c t).div_const (η ε)).congr_deriv (by field_simp),?_⟩
  unfold aCore
  linarith only [hd,mul_lt_mul_of_pos_right hh hv]

lemma IncomingRange.join (g : IncomingRange d z₀.T ε σ M)
    (Q : Entry h.S h.J h.q₀ 0 ε x z₀ r) (P : Slab h a ε r q δ s c)
    (hr : M*η ε^2 ≤ z₀.T-ε*c) (hd : Fields p 2 (ux r q δ s) (vx r q δ s) σ) (K : ℝ) :
    Joined B₀ ε σ r q δ s c (aCore d K ε σ c) (vCore d K ε σ c) := by
  have ht := right_mem_Icc.mpr P.order
  obtain ⟨hu,hv,hw⟩ := (g.fence Q P hr).compare P hd ht
  have hg := g.range Q (P.first _ ht).clock.1 hr
  have hp := eta_positive P.eps
  have hs := g.initial
  have hh : d.cost*σ < vCore d K ε σ c c := by
    simp only [vCore,sub_self,mul_zero,Real.exp_zero,mul_one]
    exact mul_lt_mul_of_pos_right (lt_add_one _) hs
  have hm := (hg.aSize.trans (div_le_div_of_nonneg_left (mul_pos d.cost_pos hs).le hp hg.rad.1)).trans_lt (div_lt_div_of_pos_right hh hp)
  have hw' := mul_lt_mul_of_pos_left hm B₀.widthX_pos
  have hv' : 2*Real.exp d.W ≤ d.cost :=
    le_mul_of_one_le_left (by positivity) d.one
  exact ⟨P.order,hd,hw.mono hw'.le,hu.trans_lt hm,
    (hv.trans hg.vSize.2).trans_lt ((mul_le_mul_of_nonneg_right hv' hs.le).trans_lt hh),
    (hw.2 c ht).1.trans_lt hw'⟩

end FoldExit.Span
