module

public import Solution.Incoming.FinitePartSize

@[expose] public section

/-! # Bounded remainder on both sides of the matching cutoff -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {E M : ℝ}
    {n : ℕ} {x : Input} {y P : ℝ → X} {pStar : X} {θ a : ℝ}
    {L e d : ℝ}

def logFactor (H : LayerBox ip B m E) (A : OperatorWindow ip) (L M : ℝ) :=
  1 + |starFactor H A M| + (3*|approachFactor H A L M| +
    (|comparisonFactor H A|+|finiteFactor H A M| * 2))

lemma FirstCorrection.before (h : FirstCorrection ip m n x y P pStar)
    (H : LayerBox ip B m E) (A : OperatorWindow ip) (hh : 1 ≤ p.h) (hx : x ∈ ball p B)
    (he : e ∈ Ioo 0 E) (hs : MatchScale e (matchTime e/e) (matchUnit e))
    (ht : matchTime e ≤ H.scale.d) (q : OuterRange H.S H.J B.ρ A e a)
    (ha : a^3 ≤ B.b/4) (u : UniformPath ip B.b M)
    (hθ : θ ∈ Icc (B.b/4) ((contact p n m x).T-a^2)) :
    let z := contact p n m x
    let v := normalized (m.run n e x) z e θ
    ‖v - Real.log (z.T-θ) • contactResidue p n (m.graph n) z - pStar‖ ≤
      |comparisonFactor H A|+|finiteFactor H A M| * 2 := by
  intro z v
  have hr := H.window.entry n x hx e he
  have ht' := hθ.2.trans_lt (sub_lt_self _ (sq_pos_of_pos q.pos))
  have hd : z.T-θ ∈ Ioc (0:ℝ) 1 :=
    ⟨sub_pos.mpr ht',(sub_le_self _ (by linarith only [hθ.1,hr.hb.1])).trans hr.time⟩
  have h₁ := h.outer H A hh hx he hs ht q (θ := θ) ⟨ha.trans hθ.1,hθ.2⟩
  have h₂ := h.regular_rate H A hh hx u (θ := θ) ⟨hθ.1,ht'⟩
  let w := Real.log (z.T-θ) • contactResidue p n (m.graph n) z
  rw [show v-w-pStar = v-P θ+(P θ-w-pStar) by abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h₂.trans (short_weight hd)))
  exact h₁.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg q.pos.le 3)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ q.pos.le q.toOuterScale.unit)))

theorem FirstCorrection.log_bound (h : FirstCorrection ip m n x y P pStar)
    (H : LayerBox ip B m E) (A : OperatorWindow ip) (hh : 1 ≤ p.h) (hx : x ∈ ball p B)
    (he : e ∈ Ioo 0 E) (hs : MatchScale e (matchTime e/e) (matchUnit e))
    (ht : matchTime e ≤ H.scale.d) (q : OuterRange H.S H.J B.ρ A e a)
    (ha : a^2 ≤ B.b/4) (u : UniformPath ip B.b M) (hL : GraphRemainder ip L)
    (hθ : θ ∈ Icc (B.b/4) ((contact p n m x).T-trackingCut H.S H.J B.ρ * η e ^ 2)) :
    let z := contact p n m x
    let v := normalized (m.run n e x) z e θ
    ‖v - Real.log (z.T-θ) • contactResidue p n (m.graph n) z‖ ≤ logFactor H A L M := by
  intro z v
  have hb := h.star_size H A hh hx u
  rw [logFactor,add_comm (1+_)]
  refine (norm_le_norm_sub_add _ pStar).trans (add_le_add ?_
    (hb.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))))
  rcases le_total θ (z.T-a^2) with h₁|h₁
  · exact (h.before H A hh hx he hs ht q ((q.toOuterScale.order (by decide : 2 ≤ 3)).trans ha)
      u (θ := θ) ⟨hθ.1,h₁⟩).trans (le_add_of_nonneg_left (by positivity))
  have hd : z.T-θ ∈ Icc (trackingCut H.S H.J B.ρ*η e^2) (a^2) :=
    ⟨by linarith only [hθ.2],by linarith only [h₁]⟩
  have h₂ := h.approach H A hh hx he hs ht q (by linarith only [ha,H.window.hb.1]) u hL hd
  dsimp only at h₂
  rw [sub_sub_cancel] at h₂
  have h₃ : a*logWeight (a^2) ≤ 2 := by
    have hi := sqrt_log_bound (sq_pos_of_pos q.pos)
      (pow_le_one₀ q.pos.le q.toOuterScale.unit)
    rwa [Real.sqrt_sq q.pos.le] at hi
  have h₄ := overlap_power he.1 (trackingCut_ge H) hd.1
  have h₅ : 0 ≤ approachFactor H A L M := (approachCost_pos _ _ _ _ _).le
  refine h₂.trans ((mul_le_mul_of_nonneg_left (show a * logWeight (a^2) +
    e*(z.T-θ)^(-(3/2:ℝ)) ≤ 3 by linarith only [h₃,h₄]) h₅).trans ?_)
  rw [mul_comm,abs_of_nonneg h₅]
  exact le_add_of_nonneg_right (by positivity)

end FoldExit.Incoming
