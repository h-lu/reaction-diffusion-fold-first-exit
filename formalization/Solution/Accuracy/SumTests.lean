module

public import Solution.Accuracy.RankWeight

public section

/-! # Sums of positive errors and the smaller of the two rank products -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
variable {p : Model} {B : Box} {m : Family} {o : Obs} {d i j k n : ℕ}
    {C c E ε s t : ℝ} {a b e τ : ℕ → ℝ} {N : ℕ → ℕ}
    {f g : ℕ → Input → ℝ} {K : Set Input} {x : Input}
variable {P P' : ℕ → ℝ} {L γ α : ℝ}

lemma sum_zero (ha : ∀ᶠ i in atTop, 0 < a i) (hb : ∀ᶠ i in atTop, 0 < b i) :
    Tendsto (fun i => a i+b i) atTop (𝓝 0) ↔
      Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) := by
  constructor
  · intro h
    exact ⟨squeeze_zero' (ha.mono fun _ h => h.le)
      (hb.mono fun _ h => le_add_of_nonneg_right h.le) h,
      squeeze_zero' (hb.mono fun _ h => h.le) (ha.mono fun _ h => le_add_of_nonneg_left h.le) h⟩
  rintro ⟨ha,hb⟩
  simpa using ha.add hb

lemma sum_bounded (ha : ∀ᶠ i in atTop, 0 < a i) (hb : ∀ᶠ i in atTop, 0 < b i) :
    belowConstant (fun i => a i+b i) ↔ belowConstant a ∧ belowConstant b := by
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨⟨C,hC,(hb.and h).mono fun _ hi => (le_add_of_nonneg_right hi.1.le).trans hi.2⟩,
      ⟨C,hC,(ha.and h).mono fun _ hi => (le_add_of_nonneg_left hi.1.le).trans hi.2⟩⟩
  rintro ⟨⟨c,hc,h₁⟩,⟨C,hC,h₂⟩⟩
  exact ⟨c+C,add_pos hc hC,(h₁.and h₂).mono fun _ hi => add_le_add hi.1 hi.2⟩

lemma minimum_large :
    Tendsto (fun i => min (P i) (P' i)) atTop atTop ↔
      Tendsto P atTop atTop ∧ Tendsto P' atTop atTop := by
  simp only [tendsto_atTop,le_min_iff,eventually_and,forall_and]

lemma minimum_above :
    aboveZero (fun i => min (P i) (P' i)) ↔ aboveZero P ∧ aboveZero P' := by
  constructor
  · rintro ⟨C,hC,h⟩
    simp only [le_min_iff,eventually_and] at h
    exact ⟨⟨C,hC,h.1⟩,⟨C,hC,h.2⟩⟩
  rintro ⟨⟨c,hc,h₁⟩,⟨C,hC,h₂⟩⟩
  exact ⟨min c C,lt_min hc hC,(h₁.and h₂).mono fun _ hi => min_le_min hi.1 hi.2⟩

lemma bounded_quotient (hτ : Tendsto τ atTop (𝓝[>] 0)) :
    boundedRatio a τ ↔ belowConstant (fun i => a i/τ i) := by
  have hτ' : ∀ᶠ i in atTop, 0 < τ i := hτ.eventually self_mem_nhdsWithin
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,(hτ'.and h).mono fun _ hi => (div_le_iff₀ hi.1).mpr hi.2⟩
  rintro ⟨C,hC,h⟩
  exact ⟨C,hC,(hτ'.and h).mono fun _ hi => (div_le_iff₀ hi.1).mp hi.2⟩

end FoldExit.Accuracy
