module

public import Solution.Inner.FieldEntry

public section

/-! # Initialization of the slow error before the fold on a growing interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {E M : ℝ}
    {e a d L K : ℝ} {z : Contact} {x : Input} {y P : ℝ → X} {pStar : X} {n : ℕ}

theorem field_overlap (H : LayerBox ip B m E) (A : OperatorWindow ip) (hh : 1 ≤ p.h)
    (u : UniformPath ip B.b M) :
    ∃ C > (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, ∀ x ∈ ball p B, ∀ y P pStar,
      FirstCorrection ip m n x y P pStar →
      let z := contact p n m x
      let r := m.run n e x
      let s := -length (unitOf e)
      fastTime z e s ∈ Icc 0 r.t ∧
      ‖fieldDiscrepancy p n (m.graph n) z pStar r e s‖ ≤ C * e^(17/16:ℝ) := by
  obtain ⟨K,hK,h⟩ := H.approach A hh u
  have := A.hG
  refine ⟨entryCost H A M K,by unfold entryCost; positivity,?_⟩
  filter_upwards [scale_eventually,h,overlap_small (trackingCut H.S H.J B.ρ) H.window.hb.1,
    Ioo_mem_nhdsGT H.window.hE] with e hs hm hd he n x hx y P pStar h₀ z r s
  have hr := H.window.entry n x hx e he
  have ht := hs.match_distance hd.1
  refine ⟨?_,entry_match H A u hs he.2 hx hd.2 hK (hm n x hx y P pStar h₀ _ ht)⟩
  have h₁ : 0 ≤ z.T-unitOf e^60 := by
    unfold z
    linarith only [hr.red.lo,hd.2,hr.hb.1]
  let C := lagConstants ip H.D H.J H.S.hI.le H.S.hY.le
  have h₂ : z.T-unitOf e^60 ≤ z.T-trackingCut H.S H.J B.ρ * η e^2 :=
    sub_le_sub_left ht.1 z.T
  rw [fastTime,show slowTime z e s = _ from hs.gap z]
  exact ⟨div_nonneg h₁ he.1.le,(hr.tracking C le_rfl ⟨h₁,h₂⟩).1⟩

end FoldExit.Inner
