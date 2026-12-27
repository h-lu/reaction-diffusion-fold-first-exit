module

public import Solution.Entry.Vertical

@[expose] public section

/-! # Entrance identities for both reactions at indices one and two -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Entry
open FoldExit.Spectral FoldExit.Geometry

variable {p : Model} {B : Box} {g f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {i j n : ℕ}
    {a b c r δ t : ℝ}

def structuredAt (g : ℝ × ℝ → ℝ) (i : ℕ) (x y : ℝ × ℝ) : Prop :=
  (0 < i → dv g y = dv g (y.1,x.2)) ∧
  (1 < i → dv g y = dv g x ∧ du g y = du g (y.1,x.2))

lemma multiplier (hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y)
    (h : ∀ j < i, ∀ᶠ y in 𝓝 x, testD j g y = 0) :
    ∀ᶠ y in 𝓝 x, structuredAt g i x y := by
  by_cases h₀ : 0 < i
  · have hv : ∀ᶠ y in 𝓝 x, dv (dv g) y = 0 := h 0 h₀
    by_cases h₁ : 1 < i
    · have hc := constant_dv hd hv (h 1 h₁)
      filter_upwards [fixed_dv hd hv,hc,fixed_du hd hc] with y hy ht hu
      exact ⟨fun _ => hy,fun _ => ⟨ht,hu⟩⟩
    exact (fixed_dv hd hv).mono fun _ hy => ⟨fun _ => hy,fun hi => (h₁ hi).elim⟩
  exact Eventually.of_forall fun _ => ⟨fun hi => (h₀ hi).elim,fun hi => (h₀ (by omega)).elim⟩

theorem multipliers (h : RegularPoint p B.b) (hi : index p B = some i) :
    let x := point p B.b
    ∀ᶠ y in 𝓝 x, structuredAt (fast p) i x y ∧ structuredAt (slow p) i x y := by
  intro x
  exact (multiplier (h.smooth.mono fun _ hy => fast_smooth hy)
    (fun _ hj => (lower_tests h hi hj).mono fun _ hy => hy.1)).and
    (multiplier (h.smooth.mono fun _ hy => slow_smooth hy)
      (fun _ hj => (lower_tests h hi hj).mono fun _ hy => hy.2))

theorem exceptional_multipliers (h : affineEntry p B) :
    ∃ c, ∀ᶠ y in 𝓝 (point p B.b), du (slow p) y = 0 ∧ dv (slow p) y = c := by
  obtain ⟨a,c,h⟩ := h
  have he : slow p =ᶠ[𝓝 (point p B.b)] line a c := h
  have hu := du_congr he
  have hv := dv_congr he
  rw [line_du] at hu
  rw [line_dv] at hv
  exact ⟨c,hu.and hv⟩

end FoldExit.Entry
