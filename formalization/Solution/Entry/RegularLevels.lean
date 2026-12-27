module

public import Solution.Entry.Multipliers

public section

/-! # Uniform choice of the entry neighborhood before the two radii -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Entry
open FoldExit.Spectral FoldExit.Geometry

variable {p : Model} {B : Box} {g f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {i j n : ℕ}
    {a b c r δ t : ℝ}

lemma point_index {B' : Box} (he : B.b = B'.b) : index p B = index p B' := by
  rcases B with ⟨b,ρ,r,δ⟩
  rcases B' with ⟨b',ρ',r',δ'⟩
  change b = b' at he
  subst b'
  rfl

theorem regular_levels {P : Box → ℝ → Prop} (ha : admissible p) (hs : small p P) :
    small p fun D e => RegularPoint p D.b ∧ P D e := by
  obtain ⟨l,hl,h⟩ := hs
  obtain ⟨d,hd,hw⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hl).mp (regular_point ha)
  refine ⟨min l d,lt_min hl hd,?_⟩
  intro b hb ρ hρ
  obtain ⟨hs,hc,r₀,hr,δ₀,hδ,E,he,hf⟩ := h b ⟨hb.1,hb.2.trans_le (min_le_left _ _)⟩
    ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  have hp : RegularPoint p b :=
    hw (show b ∈ Ioo 0 d from ⟨hb.1,hb.2.trans_le (min_le_right _ _)⟩) hc
  exact ⟨hs,hc,r₀,hr,δ₀,hδ,E,he,fun r hr δ hδ => ⟨hp,hf r hr δ hδ⟩⟩

theorem positive_index {P : Box → Family → ℝ → ℕ → Prop} (ha : admissible p)
    (hs : small p fun D E => ∀ d, index p D = some d →
      ∃ f, realizes p D f E ∧ P D f E d) :
    nonAffine p P := by
  obtain ⟨l,hl,h⟩ := regular_levels ha hs
  refine ⟨l,hl,?_⟩
  intro b hb ρ hρ
  obtain ⟨hs,hc,r₀,hr,δ₀,hδ,E,he,hf⟩ := h b hb ρ hρ
  exact ⟨hs,hc,r₀,hr,δ₀,hδ,E,he,
    fun r hr δ hδ => ⟨(hf r hr δ hδ).1.affine,(hf r hr δ hδ).2⟩⟩

end FoldExit.Entry
