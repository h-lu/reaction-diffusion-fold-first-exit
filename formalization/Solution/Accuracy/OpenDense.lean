module

public import Solution.Accuracy.TestSequence

@[expose] public section

/-! # Local large errors and the precise residual divergence predicate -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
variable {p : Model} {B : Box} {m : Family} {o : Obs} {d i j k n : ℕ}
    {C c E ε s t : ℝ} {a b e τ : ℕ → ℝ} {N : ℕ → ℕ}
    {f g : ℕ → Input → ℝ} {K : Set Input} {x : Input}
variable {U : Set ↥(ball p B)} {V : Set ↥U} {κ : ℕ → ℕ}

def exceeds (U : Set ↥(ball p B)) (f : ℕ → Input → ℝ) (τ : ℕ → ℝ) : Prop :=
  ∀ V : Set ↥U, IsOpen V → V.Nonempty → ∀ M > (0:ℝ), ∀ i : ℕ,
    ∃ k ≥ i, ∃ x ∈ V, M*τ k < f k x.val.val

lemma residual_of_exceeds (hu : IsOpen U) (hn : U.Nonempty)
    (hτ : Tendsto τ atTop (𝓝[>] 0))
    (hc : ∀ᶠ k in atTop, ContinuousOn (f k) (ball p B)) (hf : exceeds U f τ) :
    residual p B f τ := by
  obtain ⟨i,hi⟩ := eventually_atTop.mp (hc.and (hτ.eventually self_mem_nhdsWithin))
  let O (j : ℕ) : Set ↥U :=
    ⋃ k ≥ max i j, {x : U | ((j:ℝ)+1)*τ k < f k x.val.val}
  refine ⟨U,hu,hn,O,fun j => ⟨?_,?_⟩,?_⟩
  · refine isOpen_iUnion fun k => isOpen_iUnion fun hk => isOpen_lt continuous_const ?_
    exact (continuousOn_iff_continuous_domRestrict.mp (hi k ((le_max_left _ _).trans hk)).1).comp
      continuous_subtype_val
  · refine dense_iff_inter_open.mpr fun V hv hne => ?_
    obtain ⟨k,hk,x,hx,h⟩ := hf V hv hne (j+1) (by positivity) (max i j)
    exact ⟨x,hx,mem_iUnion₂.mpr ⟨k,hk,h⟩⟩
  intro x hx M t
  obtain ⟨n,hn⟩ := exists_nat_gt M
  let j := max t n
  obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp (hx j)
  have hj := (le_max_right i j).trans hk
  refine ⟨k,(le_max_left _ _).trans hj,?_⟩
  have hm : M < (j:ℝ)+1 := by
    have hnj : (n:ℝ) ≤ j := Nat.cast_le.mpr (le_max_right t n)
    linarith
  exact hm.trans ((lt_div_iff₀ (show 0 < τ k from (hi k ((le_max_left _ _).trans hk)).2)).mpr h)

lemma residual_transfer {τ' : ℕ → ℝ} (h : residual p B f τ)
    (ht : ∀ M : ℝ, ∃ L : ℝ, ∀ᶠ k in atTop, ∀ x ∈ ball p B,
      L < f k x/τ k → M < g k x/τ' k) :
    residual p B g τ' := by
  obtain ⟨U,hu,hn,O,hO,hx⟩ := h
  refine ⟨U,hu,hn,O,hO,?_⟩
  intro x h M i
  obtain ⟨L,hL⟩ := ht M
  obtain ⟨j,hj⟩ := eventually_atTop.mp hL
  obtain ⟨k,hk,hh⟩ := hx x h L (max i j)
  exact ⟨k,(le_max_left _ _).trans hk,hj k ((le_max_right _ _).trans hk) _ x.val.property hh⟩

lemma residual_mono (h : residual p B f τ) (hτ : Tendsto τ atTop (𝓝[>] 0))
    (ht : ∀ᶠ k in atTop, ∀ x ∈ ball p B, f k x ≤ g k x) :
    residual p B g τ := by
  refine residual_transfer h fun M => ⟨M,?_⟩
  filter_upwards [ht,hτ.eventually self_mem_nhdsWithin] with k hk h₀ x hx hh
  exact hh.trans_le (div_le_div_of_nonneg_right (hk _ hx) (le_of_lt h₀))

end FoldExit.Accuracy
