module

public import Solution.Accuracy.OpenDense

@[expose] public section

/-! # Subsequences with arbitrarily large scale relative to tolerance -/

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

lemma choose_large (h : ¬ boundedRatio a τ) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧
      ∀ M : ℝ, ∀ᶠ i in atTop, M*τ (κ i) < a (κ i) ∨ τ (κ i) < 0 := by
  have he (i : ℕ) : ∃ k ≥ i, ((i:ℝ)+1)*τ k < a k := by
    by_contra! hh
    exact h ⟨i+1,by positivity,eventually_atTop.mpr ⟨i,hh⟩⟩
  choose κ hk hκ using he
  refine ⟨κ,tendsto_atTop_mono hk tendsto_id,?_⟩
  intro M
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)] with i hi
  rcases lt_or_ge (τ (κ i)) 0 with h|h
  · exact .inr h
  exact .inl ((mul_le_mul_of_nonneg_right (hi.trans (le_add_of_nonneg_right one_pos.le)) h).trans_lt
    (hκ i))

def dominates (a τ : ℕ → ℝ) (κ : ℕ → ℕ) :=
  ∀ M : ℝ, ∀ᶠ i in atTop, M*τ (κ i) < a (κ i)

lemma unbounded (hτ : Tendsto τ atTop (𝓝[>] 0)) (h : ¬ boundedRatio a τ) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ dominates a τ κ := by
  obtain ⟨κ,hκ,h⟩ := choose_large h
  refine ⟨κ,hκ,?_⟩
  intro M
  filter_upwards [h M,(hτ.comp hκ).eventually self_mem_nhdsWithin] with i hi hi'
  exact hi.resolve_right (not_lt.mpr (le_of_lt hi'))

lemma exceeds_of_local (hκ : Tendsto κ atTop atTop) (ha : dominates a τ κ)
    (h : ∀ V : Set ↥U, IsOpen V → V.Nonempty → ∃ c > (0:ℝ), ∀ᶠ i in atTop,
      ∃ x ∈ V, c*a (κ i) ≤ f (κ i) x.val.val) : exceeds U f τ := by
  intro V ho hn M _ j
  obtain ⟨c,hc,ht⟩ := h V ho hn
  obtain ⟨i,hi,h₁,x,hx,h₂⟩ := ((hκ.eventually (eventually_ge_atTop j)).and
    ((ha (M/c)).and ht)).exists
  refine ⟨κ i,hi,x,hx,lt_of_lt_of_le ?_ h₂⟩
  rw [mul_comm c,← div_lt_iff₀ hc, mul_div_right_comm]
  exact h₁

lemma bounded_add (h : boundedRatio a τ) (h' : boundedRatio b τ) :
    boundedRatio (fun i => a i+b i) τ := by
  obtain ⟨C,hC,h₁⟩ := h
  obtain ⟨L,hL,h₂⟩ := h'
  refine ⟨C+L,add_pos hC hL,?_⟩
  filter_upwards [h₁,h₂] with i hi hi'
  rw [add_mul]
  exact add_le_add hi hi'

end FoldExit.Accuracy
