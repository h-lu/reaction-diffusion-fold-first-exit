module

public import Solution.Incoming.ApproachBound

@[expose] public section

/-! # A uniform comparison down to the tracking scale -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {E M : ℝ}
    {n : ℕ} {x : Input} {y P : ℝ → X} {pStar : X} {θ a : ℝ}
    {L e d : ℝ}

def approachFactor (H : LayerBox ip B m E) (A : OperatorWindow ip) (L M : ℝ) :=
  let C := lagConstants ip H.D H.J H.S.hI.le H.S.hY.le
  let I := memoryBound ip B.b B.ρ
  approachCost (comparisonFactor H A)
    (actualRegular A C B.b L M + regularFactor A H.J B.b M I)
    (psiSize A M) (actualFactor A C B.b L) (finiteFactor H A M)

lemma trackingCut_ge (H : LayerBox ip B m E) :
    1 ≤ trackingCut H.S H.J B.ρ :=
  (lagConstants ip H.D H.J H.S.hI.le H.S.hY.le).hM.trans (le_max_left _ _)

theorem FirstCorrection.approach (h : FirstCorrection ip m n x y P pStar)
    (H : LayerBox ip B m E) (A : OperatorWindow ip) (hh : 1 ≤ p.h) (hx : x ∈ ball p B)
    (he : e ∈ Ioo 0 E) (hs : MatchScale e (matchTime e/e) (matchUnit e))
    (ht : matchTime e ≤ H.scale.d) (q : OuterRange H.S H.J B.ρ A e a) (ha : a^2 ≤ B.b/2)
    (hM : UniformPath ip B.b M) (hL : GraphRemainder ip L)
    (hd : d ∈ Icc (trackingCut H.S H.J B.ρ * η e ^ 2) (a^2)) :
    let z := contact p n m x
    let u := normalized (m.run n e x) z e (z.T-d)
    ‖u - Real.log d • contactResidue p n (m.graph n) z - pStar‖ ≤
      approachFactor H A L M * (a * logWeight (a^2) + e*d^(-(3/2:ℝ))) := by
  intro z u
  let C := lagConstants ip H.D H.J H.S.hI.le H.S.hY.le
  have hr := H.window.entry n x hx e he
  have hc := H.window.charts n
  rw [H.window.graph] at hc
  have hd0 := (overlap_scale he.1 (trackingCut_ge H) hd.1).1
  have hcut : B.b/4 ≤ z.T-a^2 := by linarith only [ha,hr.red.lo]
  have hnear := sub_le_sub_left hd.2 z.T
  have hbefore := sub_le_sub_left hd.1 z.T
  have h₁ := hr.late_difference C A hc hL hM q.eps_inc hcut hnear hbefore
    (h.memory_bound H hh hx) h.equation
  rw [sub_sub_cancel,sub_sub_cancel] at h₁
  have h₂ := h.regular_rate H A hh hx hM (θ := z.T-d)
    ⟨hcut.trans hnear,sub_lt_self _ hd0⟩
  dsimp only [regularized] at h₂
  rw [sub_sub_cancel] at h₂
  exact approach_bound ⟨q.pos,q.toOuterScale.unit⟩ he.1 ⟨hd0,hd.2⟩
    (h.at_cutoff H A hh hx he hs ht q) h₁ h₂

theorem LayerBox.approach (H : LayerBox ip B m E) (A : OperatorWindow ip)
    (hh : 1 ≤ p.h) (hM : UniformPath ip B.b M) :
    ∃ C > (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, ∀ x ∈ ball p B, ∀ y P pStar,
      FirstCorrection ip m n x y P pStar →
      ∀ d ∈ Icc (trackingCut H.S H.J B.ρ * η e ^ 2) (cutoffUnit e ^ 2),
        let z := contact p n m x
        let u := normalized (m.run n e x) z e (z.T-d)
        ‖u - Real.log d • contactResidue p n (m.graph n) z - pStar‖ ≤
          C * (cutoffUnit e * logWeight (cutoffUnit e ^ 2) + e*d^(-(3/2:ℝ))) := by
  obtain ⟨L,hL⟩ := graph_remainder ip
  refine ⟨approachFactor H A L M,approachCost_pos _ _ _ _ _,?_⟩
  have ht : Tendsto (fun e => cutoffUnit e ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using cutoffUnit_zero.pow 2
  filter_upwards [match_scale H.scale.hd,outer_range H.S H.J B.ρ A H.window.hb.1,
    ht.eventually (gt_mem_nhds (half_pos H.window.hb.1)),Ioo_mem_nhdsGT H.window.hE]
    with e h₁ q h₂ he n x hx y P pStar h d hd
  exact h.approach H A hh hx he h₁.1 h₁.2 q (le_of_lt h₂) hM hL hd

end FoldExit.Incoming
