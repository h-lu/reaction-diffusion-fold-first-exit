module

public import Solution.Incoming.OuterPoint

@[expose] public section

/-! # Matching up to the cutoff distance, uniformly in projection and input -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box}
    {S : StripData ip D B.b} {J : LagRates} {q₀ e s t k N : ℝ}
    {n : ℕ} {x : Input} {z : Contact} {r : Run} {A : OperatorWindow ip}
    {a θ : ℝ}
    {m : Family} {E : ℝ} {y P : ℝ → X} {pStar : X}

lemma Entry.outer_source (h : Entry S J q₀ n e x z r)
    (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (q : OuterRange S J B.ρ A e a) (hθ : θ ∈ Icc (a^3) (z.T-a^2)) :
    spatial p 0 (slowDefect ip n r z e θ) ≤ defectFactor A (commonSize S J B.ρ)*a^3 := by
  have hs := q.toOuterScale
  have hp := pow_pos hs.pos 3
  have ht : θ ∈ Icc (a^3/2) (z.T-a^2) := ⟨(half_lt_self hp).le.trans hθ.1,hθ.2⟩
  have w := h.outer_window q ht
  have y := h.outer_point q ht
  have hU := commonSize_pos S J B.ρ
  have hd := (w.decay h hc).trans (hs.decay A hU.le hθ.1)
  have ht' := right_mem_Icc.mpr w.order
  have hu := (h.small_fields _ (Ioc_subset_Icc_self (w.inRun ht'))).1
  obtain ⟨V,_,hv,_⟩ := h.red.velocity y.time
  have hb := outer_defect A hc h.he.1 q.eps_inc hu y.domain (w.lap h ht')
    ⟨_,hv⟩ y.fast y.slow hd (normalized r z e θ)
  simp only [normalized,sub_self,map_zero,sub_zero] at hb
  exact hb.trans (hs.defect A hU.le)

def comparisonFactor (H : LayerBox ip B m E) (A : OperatorWindow ip) :=
  Real.exp (2*(2*A.linear)) * (matchingCost H A + 4*defectFactor A (commonSize H.S H.J B.ρ))

lemma FirstCorrection.outer (h : FirstCorrection ip m n x y P pStar)
    (H : LayerBox ip B m E) (A : OperatorWindow ip) (hh : 1 ≤ p.h) (hx : x ∈ ball p B)
    (he : e ∈ Ioo 0 E) (hs : MatchScale e (matchTime e/e) (matchUnit e))
    (ht : matchTime e ≤ H.scale.d) (q : OuterRange H.S H.J B.ρ A e a)
    (hθ : θ ∈ Icc (a^3) ((contact p n m x).T-a^2)) :
    ‖normalized (m.run n e x) (contact p n m x) e θ-P θ‖ ≤ comparisonFactor H A * a^3 := by
  have h₀ := h.initial H A hh hx he hs ht
  dsimp only at h₀
  rw [q.toOuterScale.matching] at h₀
  have hc := H.window.charts n
  rw [H.window.graph] at hc
  have hr := H.window.entry n x hx e he
  have ha := q.toOuterScale.pos
  have hp := hr.outer_point q ⟨(half_lt_self (pow_pos ha 3)).le.trans hθ.1,hθ.2⟩
  have hU := commonSize_pos H.S H.J B.ρ
  have h₁ := hr.compare hc A h.equation (pow_nonneg ha.le 3) hθ.1 hp.time.2 hp.stop
    (mul_nonneg (defectFactor_nonneg A hU.le) (pow_nonneg ha.le 3))
    (fun t hy => hr.outer_source hc q ⟨hy.1,hy.2.trans hθ.2⟩)
  unfold comparisonFactor
  rw [mul_assoc,add_mul,mul_assoc 4]
  exact h₁.trans (mul_le_mul_of_nonneg_left (add_le_add h₀ le_rfl) (Real.exp_pos _).le)

theorem FirstCorrection.at_cutoff (h : FirstCorrection ip m n x y P pStar)
    (H : LayerBox ip B m E) (A : OperatorWindow ip) (hh : 1 ≤ p.h) (hx : x ∈ ball p B)
    (he : e ∈ Ioo 0 E) (hs : MatchScale e (matchTime e/e) (matchUnit e))
    (ht : matchTime e ≤ H.scale.d) (q : OuterRange H.S H.J B.ρ A e a) :
    let z := contact p n m x
    ‖normalized (m.run n e x) z e (z.T-a^2) - P (z.T-a^2)‖ ≤ comparisonFactor H A * a^3 := by
  have hr := H.window.entry n x hx e he
  exact h.outer H A hh hx he hs ht q (right_mem_Icc.mpr
    (le_sub_iff_add_le.mpr (q.initial.trans hr.red.lo)))

end FoldExit.Incoming
