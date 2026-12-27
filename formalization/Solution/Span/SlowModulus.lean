module

public import Solution.Span.CoreFence

@[expose] public section

/-! # Integrating the square root loss up to the entrance of the inner interval -/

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

lemma vector_ceiling (hst : s ≤ t) (hc : ContinuousOn U (Icc s t)) (ha : ContinuousOn α (Icc s t))
    (hs : ‖U s‖ < α s) (hd : ∀ x ∈ Ioc s t, ∃ V d, HasDerivWithinAt U V (Iic x) x ∧
      HasDerivAt α d x ∧ ‖V‖ < d) : ‖U t‖ < α t := by
  by_contra! hh
  obtain ⟨x,hx,he,hp⟩ := first_level hst (hc.norm.sub ha) (B:=0)
    (sub_neg.mpr hs) (sub_nonneg.mpr hh)
  obtain ⟨V,d,h₁,h₂,h₃⟩ := hd x hx
  have he' : ‖U x‖ = α x := sub_eq_zero.mp he
  by_cases hn : 0 < α x
  · exact he'.not_lt (vector_test hx.1 h₁ h₂ hn (fun _ hy => sub_neg.mp (hp _ hy)) he'.le h₃)
  have hd' := left_contact (L:=0) (hasDerivAt_const (x:=x) (0:ℝ)).hasDerivWithinAt
    h₂.hasDerivWithinAt (show (0:ℝ) = α x from le_antisymm
      ((norm_nonneg _).trans he'.le) (not_lt.mp hn)) (by
        filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
        simpa only [sub_zero,zero_mul,add_zero] using (norm_nonneg (U y)).trans
          (sub_neg.mp (hp y ⟨hy.1.le,hy.2⟩)).le)
  linarith only [hd',h₃,norm_nonneg V]

lemma root_increment (he : 0 < ε) (hK : 0 < K) (hst : s ≤ t)
    (hc : ContinuousOn U (Icc s t))
    (hr : ∀ x ∈ Icc s t, HasDerivAt (root Z ε) (-ε/(2*root Z ε x)) x ∧ 0 < root Z ε x)
    (hd : ∀ x ∈ Ioc s t, ∃ V, HasDerivWithinAt U V (Iic x) x ∧
      ‖V‖ ≤ ε*K / root Z ε x) :
    ‖U t-U s‖ ≤ 5*K*root Z ε s := by
  let b := fun x => 5*K*root Z ε s - 4*K*root Z ε x
  have hh : ContinuousOn (root Z ε) (Icc s t) :=
    fun _ hx => (hr _ hx).1.continuousAt.continuousWithinAt
  have hb : ContinuousOn b (Icc s t) := continuousOn_const.sub (continuousOn_const.mul hh)
  have hp := mul_pos hK (hr _ (left_mem_Icc.mpr hst)).2
  refine (vector_ceiling hst (hc.sub continuousOn_const) hb ?_ ?_).le.trans
    (sub_le_self _ (mul_nonneg (by positivity) (hr _ (right_mem_Icc.mpr hst)).2.le))
  · simp only [Pi.sub_apply,sub_self,norm_zero,b]; linarith only [hp]
  intro x hx
  obtain ⟨V,hV,hg⟩ := hd x hx
  obtain ⟨h₁,h₂⟩ := hr x (Ioc_subset_Icc_self hx)
  refine ⟨_,_,hV.sub_const (U s), (h₁.const_mul (4*K)).const_sub _,hg.trans_lt ?_⟩
  field_simp
  linarith

def FactorsX.slowCost (d : FactorsX B₀) := B₀.slowX*d.cost

lemma FactorsX.slowCost_pos (d : FactorsX B₀) : 0 < d.slowCost :=
  mul_pos B₀.slowX_pos d.cost_pos

lemma IncomingRange.modulus (g : IncomingRange d z₀.T ε σ M)
    (Q : Entry h.S h.J h.q₀ 0 ε x z₀ r) (P : Slab h a ε r q δ s T)
    (hr : M*η ε^2 ≤ z₀.T-ε*T) (hd : Fields p 2 (ux r q δ s) (vx r q δ s) σ)
    (ht : t ∈ Icc s T) :
    ‖vx r q δ T - vx r q δ t‖ ≤ 5*(d.slowCost*σ)*root z₀.T ε t := by
  have hr' (y : ℝ) (hy : y ∈ Icc t T) := g.range Q
    (P.first y ⟨ht.1.trans hy.1,hy.2⟩).clock.1
    (hr.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hy.2 P.eps.le) _))
  refine root_increment P.eps (mul_pos d.slowCost_pos g.initial) ht.2
    (P.coords.2.1.mono (Icc_subset_Icc_left ht.1))
    (fun y hy => ⟨(hr' y hy).root_deriv,(hr' y hy).root_pos⟩) ?_
  intro y hy
  have hi : y ∈ Icc s T := ⟨ht.1.trans hy.1.le,hy.2⟩
  have hh := ((g.fence Q P hr).compare P hd hi).2.2
  obtain ⟨V,hV,hb⟩ := (P.cut hi).slow g.small.1 hh (right_mem_Icc.mpr hi.1)
  refine ⟨V,hV,hb.trans ?_⟩
  rw [← mul_assoc B₀.L,FactorsX.slowCost,mul_div_assoc,mul_assoc B₀.slowX,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hr' _ (Ioc_subset_Icc_self hy)).aSize B₀.slowX_pos.le) P.eps.le

end FoldExit.Span
