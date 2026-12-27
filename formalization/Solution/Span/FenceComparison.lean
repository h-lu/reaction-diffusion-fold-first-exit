module

public import Solution.Span.BarrierRates

public section

/-! # Simultaneous first contact for the mean, slow field and full fast field -/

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

lemma Fence.restrict (H₀ : Fence B₀ ε σ r s T α β) (ht : t ≤ T) :
    Fence B₀ ε σ r s t α β :=
  ⟨H₀.small,H₀.inc.mono (Icc_subset_Icc_right ht),fun _ hu => H₀.size _ ⟨hu.1,hu.2.trans ht⟩,
    fun _ hu => H₀.slow _ ⟨hu.1,hu.2.trans ht⟩,fun _ hu => H₀.mean _ ⟨hu.1,hu.2.trans ht⟩⟩

lemma Fence.past (H₀ : Fence B₀ ε σ r s T α β)
    (hd : Fields p 2 (ux r q δ s) (vx r q δ s) σ) (ht : t ∈ Icc s T)
    (hp : ∀ y ∈ Icc s t, ‖vx r q δ y‖ ≤ β y ∧ ‖ux r q δ y‖ ≤ B₀.widthX*α y) :
    Sustained p r q δ s t (B₀.widthX*α t) := by
  have hα (y : ℝ) (hy : y ∈ Icc s T) : σ < α y :=
    (H₀.size y hy).floor.trans_le (H₀.size y hy).order
  have hw (y : ℝ) (hy : y ∈ Icc s T) : α y ≤ B₀.widthX*α y :=
    le_mul_of_one_le_left (hd.fast.nn.trans (hα _ hy).le) B₀.widthX_one
  refine ⟨hd.mono ((hα _ ht).le.trans (hw _ ht)),?_⟩
  intro y hy
  have hy' : y ∈ Icc s T := ⟨hy.1,hy.2.trans ht.2⟩
  have hm := H₀.inc hy' ht hy.2
  exact ⟨(hp _ hy).2.trans (mul_le_mul_of_nonneg_left hm B₀.widthX_pos.le),
    (hp _ hy).1.trans ((H₀.size _ hy').order.trans (hm.trans (hw _ ht)))⟩

lemma Fence.end_bound (H₀ : Fence B₀ ε σ r s T α β) (P : Slab h a ε r q δ s T)
    (hd : Fields p 2 (ux r q δ s) (vx r q δ s) σ) :
    |ax r q δ T| < α T ∧ ‖vx r q δ T‖ < β T ∧ ‖ux r q δ T‖ < B₀.widthX*α T := by
  obtain ⟨ha,hv,hu⟩ := P.coords
  have hα : ContinuousOn α (Icc s T) :=
    fun _ hx => (H₀.mean _ hx).choose_spec.1.continuousAt.continuousWithinAt
  have hβ : ContinuousOn β (Icc s T) :=
    fun _ hx => (H₀.slow _ hx).choose_spec.1.continuousAt.continuousWithinAt
  have hh := three_levels P.order (ha.abs.sub hα) (hv.norm.sub hβ)
    (hu.norm.sub (continuousOn_const.mul hα : ContinuousOn (fun x => B₀.widthX*α x) (Icc s T)))
  simp only [Pi.sub_apply,sub_neg,sub_nonpos] at hh
  have hs := H₀.size _ (left_mem_Icc.mpr P.order)
  have hs' := hs.floor.trans_le hs.order
  refine hh ⟨((ax_le _ _ _ _).trans hd.fast.norm).trans_lt hs',
    hd.slow.norm.trans_lt hs.floor,(hd.fast.norm.trans_lt hs').trans_le
      (le_mul_of_one_le_left (hd.fast.nn.trans hs'.le) B₀.widthX_one)⟩ ?_
  intro t ht hp h₁ h₂ h₃
  have ht' := Ioc_subset_Icc_self ht
  have hT := right_mem_Icc.mpr ht.1.le
  have hb := H₀.past hd ht' (q:=q) (δ:=δ) (by
    intro y hy
    rcases hy.2.eq_or_lt with rfl|h
    · exact ⟨h₂,h₃⟩
    exact ⟨(hp y ⟨hy.1,h⟩).2.1.le,(hp y ⟨hy.1,h⟩).2.2.le⟩)
  have hq := P.cut ht'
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

theorem Fence.compare (H₀ : Fence B₀ ε σ r s T α β) (P : Slab h a ε r q δ s T)
    (hd : Fields p 2 (ux r q δ s) (vx r q δ s) σ) (ht : t ∈ Icc s T) :
    |ax r q δ t| ≤ α t ∧ ‖vx r q δ t‖ ≤ β t ∧ Sustained p r q δ s t (B₀.widthX*α t) := by
  have hb := (H₀.restrict ht.2).end_bound (P.cut ht) hd
  refine ⟨hb.1.le,hb.2.1.le,H₀.past hd ht ?_⟩
  intro y hy
  have hy' : y ∈ Icc s T := ⟨hy.1,hy.2.trans ht.2⟩
  have h₁ := (H₀.restrict hy'.2).end_bound (P.cut hy') hd
  exact ⟨h₁.2.1.le,h₁.2.2.le⟩

end FoldExit.Span
