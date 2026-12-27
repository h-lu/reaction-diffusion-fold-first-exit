module

public import Solution.Span.ApproachFence

@[expose] public section

/-! # Retention of pre-fold history when switching comparison functions -/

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

structure Joined (B₀ : Bounds h a) (ε σ : ℝ) (r q : Run) (δ s c : ℝ)
    (α β : ℝ → ℝ) : Prop where
  left : s ≤ c
  init : Fields p 2 (ux r q δ s) (vx r q δ s) σ
  past : Sustained p r q δ s c (B₀.widthX*α c)
  now : |ax r q δ c| < α c ∧ ‖vx r q δ c‖ < β c ∧ ‖ux r q δ c‖ < B₀.widthX*α c

lemma Joined.retain (Q : Joined B₀ ε σ r q δ s c α β)
    (H₀ : Fence B₀ ε σ r c T α β) (ht : t ∈ Icc c T)
    (hp : ∀ y ∈ Icc c t, ‖vx r q δ y‖ ≤ β y ∧ ‖ux r q δ y‖ ≤ B₀.widthX*α y) :
    Sustained p r q δ s t (B₀.widthX*α t) := by
  have hi := Q.past.mono (mul_le_mul_of_nonneg_left
    (H₀.inc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1) B₀.widthX_pos.le)
  refine ⟨hi.1,?_⟩
  intro y hy
  rcases le_total y c with h|h
  · exact hi.2 y ⟨hy.1,h⟩
  have hm := H₀.inc ⟨h,hy.2.trans ht.2⟩ ht hy.2
  have hv := (hp y ⟨h,hy.2⟩).1.trans ((H₀.size _ ⟨h,hy.2.trans ht.2⟩).order.trans hm)
  exact ⟨(hp y ⟨h,hy.2⟩).2.trans (mul_le_mul_of_nonneg_left hm B₀.widthX_pos.le),
    hv.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hv) B₀.widthX_one)⟩

lemma Joined.end_bound (Q : Joined B₀ ε σ r q δ s c α β)
    (H₀ : Fence B₀ ε σ r c T α β) (P : Slab h a ε r q δ s T) (hc : c ≤ T) :
    |ax r q δ T| < α T ∧ ‖vx r q δ T‖ < β T ∧ ‖ux r q δ T‖ < B₀.widthX*α T := by
  have hd := Q.init
  obtain ⟨ha,hv,hu⟩ := P.coords
  have hi := Icc_subset_Icc Q.left (le_refl T)
  have hα : ContinuousOn α (Icc c T) :=
    fun _ hx => (H₀.mean _ hx).choose_spec.1.continuousAt.continuousWithinAt
  have hβ : ContinuousOn β (Icc c T) :=
    fun _ hx => (H₀.slow _ hx).choose_spec.1.continuousAt.continuousWithinAt
  have hh := three_levels hc ((ha.mono hi).abs.sub hα) ((hv.mono hi).norm.sub hβ)
    ((hu.mono hi).norm.sub (continuousOn_const.mul hα : ContinuousOn (fun x => B₀.widthX*α x) (Icc c T)))
  simp only [Pi.sub_apply,sub_neg,sub_nonpos] at hh
  refine hh Q.now ?_
  intro t ht hp h₁ h₂ h₃
  have ht' := Ioc_subset_Icc_self ht
  have hT := right_mem_Icc.mpr (Q.left.trans ht.1.le)
  have hb := Q.retain H₀ ht' (by
    intro y hy
    rcases hy.2.eq_or_lt with rfl|h
    · exact ⟨h₂,h₃⟩
    exact ⟨(hp y ⟨hy.1,h⟩).2.1.le,(hp y ⟨hy.1,h⟩).2.2.le⟩)
  have hq := P.cut (hi ht')
  have hz := H₀.size t ht'
  obtain ⟨_,hd₁,hb₁⟩ := hq.mean_test H₀.small hd hb hT hz h₂
  obtain ⟨_,hd₂,hb₂⟩ := hq.slow H₀.small.1 hb hT
  obtain ⟨_,hd₃,hb₃⟩ := H₀.mean t ht'
  obtain ⟨_,hd₄,hb₄⟩ := H₀.slow t ht'
  rw [← mul_assoc B₀.L] at hb₂
  exact ⟨scalar_test ht.1 hd₁ hd₃ (fun _ hy => (hp _ hy).1) h₁ hb₁ hb₃,
    vector_test ht.1 hd₂ hd₄ (hd.fast.nn.trans_lt hz.floor) (fun _ hy => (hp _ hy).2.1)
      h₂ (hb₂.trans_lt hb₄),
    hq.improve_fast H₀.small hd hb hT (hz.floor.trans_le hz.order) h₁ (h₂.trans hz.order)⟩


theorem Joined.compare (Q : Joined B₀ ε σ r q δ s c α β)
    (H₀ : Fence B₀ ε σ r c T α β) (P : Slab h a ε r q δ s T) (ht : t ∈ Icc c T) :
    |ax r q δ t| ≤ α t ∧ ‖vx r q δ t‖ ≤ β t ∧ Sustained p r q δ s t (B₀.widthX*α t) := by
  have hb := Q.end_bound (H₀.restrict ht.2) (P.cut ⟨Q.left.trans ht.1,ht.2⟩) ht.1
  refine ⟨hb.1.le,hb.2.1.le,Q.retain H₀ ht ?_⟩
  intro y hy
  have h₁ := Q.end_bound (H₀.restrict (hy.2.trans ht.2))
    (P.cut ⟨Q.left.trans hy.1,hy.2.trans ht.2⟩) hy.1
  exact ⟨h₁.2.1.le,h₁.2.2.le⟩

end FoldExit.Span
