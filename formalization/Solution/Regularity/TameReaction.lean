module

public import Solution.Regularity.CompositionNorm

public section

/-! # A bound linear in the higher norm for smooth scalar reactions -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularity
open FoldExit.Spectral

open MeasureTheory
variable {p : Model} {f g u v : ℝ → ℝ} {w y : X} {D A B C M R K L t s : ℝ}
    {k i j n N : ℕ} {b : Bool}
variable {r : Reaction} {e : ℝ}
variable {c : ℕ → ℝ}

lemma choose_scale (hC : 0 ≤ C) (hK : 0 ≤ K) (k : ℕ) :
    ∃ D ≥ (1:ℝ), D^k ≤ 1+K ∧ ∀ {w : X}, ‖w‖ ≤ C → Sob p k w K → Sob p k w ((C+1)*D^k) := by
  by_cases hk : k = 0
  · subst k
    refine ⟨1,le_rfl,by simpa using hK,?_⟩
    intro w hw _
    rw [pow_zero,mul_one,sob_zero]
    exact hw.trans (le_add_of_nonneg_right one_pos.le)
  have ht : 1 ≤ 1+K := le_add_of_nonneg_right hK
  let D := (1+K)^(1/(k:ℝ))
  have hd : 1 ≤ D := Real.one_le_rpow ht (by positivity)
  have he : D^k = 1+K := by
    unfold D
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+K),
      one_div,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk),Real.rpow_one]
  refine ⟨D,hd,he.le,fun _ h => h.mono ?_⟩
  rw [he]
  exact (le_add_of_nonneg_left one_pos.le).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left hC))

theorem tame_reaction (hL : 0 < p.L) (h : regularOn r R) (k : ℕ)
    (hC : 0 ≤ C) (hR : embedding p*C ≤ R) :
    ∃ M ≥ (1:ℝ), ∀ {e K : ℝ} {w y : X}, |e| ≤ R → ‖w‖ ≤ C → ‖y‖ ≤ C →
      Sob p k w K → Sob p k y K → Sob p k (react p r e w y) (M*(1+K)) := by
  obtain ⟨M,hm,h'⟩ := composition_scale hL h k (C+1)
  refine ⟨M,hm,?_⟩
  intro e K w y he hw hy hw' hy'
  obtain ⟨D,hd,hk,hb⟩ := choose_scale (p := p) hC hw'.nn k
  have hi := fun N => domain_of_bound hL ((norm_proj_le N w).trans hw)
    ((norm_proj_le N y).trans hy) hR he
  have hc : C ≤ C+1 := le_add_of_nonneg_right one_pos.le
  exact (h' hi hd (hw.trans hc) (hy.trans hc) (hb hw hw') (hb hy hy')).mono
    (mul_le_mul_of_nonneg_left hk (zero_le_one.trans hm))

end FoldExit.Regularity
