module

public import Solution.Entry.Index

public section

/-! # Activity of the slow coupling and the two separate germs below a positive index -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Entry
open FoldExit.Spectral FoldExit.Geometry

variable {p : Model} {B : Box} {g f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {i j n : ℕ}
    {a b c r δ t : ℝ}

lemma first_success (hi : index p B = some i) :
    detects p B i ∧ ∀ j < i, ¬ detects p B j := by
  unfold index at hi
  split_ifs at hi with h₀ h₁ h₂
  · obtain rfl := Option.some.inj hi
    exact ⟨h₀,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
  · obtain rfl := Option.some.inj hi
    exact ⟨h₁,fun j hj => (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)).symm ▸ h₀⟩
  · obtain rfl := Option.some.inj hi
    refine ⟨h₂,?_⟩
    intro j hj
    interval_cases j <;> assumption

lemma slow_active (h : RegularPoint p B.b) (hi : index p B = some i) (hp : 0 < i) :
    active p B (du (slow p)) := by
  intro hu
  have hv : ¬ active p B (dv (dv (slow p))) :=
    fun hv => (first_success hi).2 0 hp (.inl hv)
  have ha : affineEntry p B := affine_germ
    (h.smooth.mono fun _ hy => slow_smooth hy) hu (not_not.mp hv)
  exact (vanishes ha i) (first_success hi).1

theorem lower_tests (h : RegularPoint p B.b) (hi : index p B = some i) (hj : j < i) :
    ∀ᶠ y in 𝓝 (point p B.b), testD j (fast p) y = 0 ∧ testD j (slow p) y = 0 := by
  have ha := (first_success hi).2 j hj
  have hu := slow_active h hi (Nat.zero_le j |>.trans_lt hj)
  have hf : ¬ active p B (testD j (fast p)) := fun he => ha (.inr ⟨he,hu⟩)
  have hg : ¬ active p B (testD j (slow p)) := fun he => ha (.inl he)
  unfold active at hf hg
  exact (not_not.mp hf).and (not_not.mp hg)

end FoldExit.Entry
