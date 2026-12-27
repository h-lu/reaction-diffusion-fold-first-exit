module

public import Solution.Inner.WeightedSource

@[expose] public section

/-! # Nonlinear source estimate with a single undiminished highest derivative -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {hL : 0 < p.L} {gp : GraphParams p} {n k : ℕ}
    {x y : ℝ × X} {α β B C : ℝ}

def zCost (gp : GraphParams p) := 2*gp.C₁*gp.R_g

lemma zCost_pos (gp : GraphParams p) : 0 < zCost gp :=
  mul_pos (mul_pos zero_lt_two gp.hC₁_pos) gp.hR_pos

def lowerCost (k : ℕ) (C B : ℝ) := C + chains k * (C*B^k)

lemma lowerCost_nonneg (k : ℕ) (hc : 0 ≤ C) (hb : 1 ≤ B) : 0 ≤ lowerCost k C B := by
  have := chains_nonneg k
  unfold lowerCost
  positivity

def HistoryJets (gp : GraphParams p) (C : ℝ) : Prop :=
  ∀ n (q z : ℝ × X), q ∈ histSet gp → ∀ j : ℕ, j ≤ 5 →
      ‖iteratedFDeriv ℝ j (histNonlin p gp n) (z,q)‖ ≤ C

lemma weighted_bound (hL : 0 < p.L) (n : ℕ) (hk : k ∈ Ioc 0 5)
    (hx : x ∈ histSet gp) (hβ : β ∈ Icc (tier gp k) gp.ηmax)
    (hc : 0 ≤ C) (ho : HistoryJets gp C) (hb : 1 ≤ B)
    (hi : ∀ j : ℕ, 0 < j → j < k →
      ‖iteratedFDeriv ℝ j (trajectory hL gp n (weight gp k)) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (weightedSource hL gp n k β) x‖ ≤
      zCost gp*‖iteratedFDeriv ℝ k (trajectory hL gp n β) x‖ + lowerCost k C B := by
  have hw := (weight_le gp k).trans hβ.1
  have hw' := weight_pos gp k
  have hw₁ := trajectory_at hL n hk.2 ⟨le_rfl,hw.trans hβ.2⟩ hx
  have hw₂ := trajectory_at hL n hk.2 ⟨hw,hβ.2⟩ hx
  have ha : k*weight gp k ≤ β :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) hw'.le).trans hβ.1
  have hl := (zCost_pos gp).le
  refine history_bound (β := β) (source_smooth hL n hk.2 hx hβ)
    (add_nonneg (mul_nonneg hl (norm_nonneg _)) (lowerCost_nonneg _ hc hb)) ?_
  intro t
  have he : fieldAt β (weightedSource hL gp n k β) t =ᶠ[𝓝 x]
      fun q => histNonlin p gp n
        (fieldAt (weight gp k) (trajectory hL gp n (weight gp k)) t q,q) := by
    filter_upwards [(hist_open gp).mem_nhds hx] with q hq
    exact source_at hL n k hq (hw'.le.trans hw) t
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds,lowerCost,← add_assoc]
  have h₁ : (k:WithTop ℕ∞) ≤ 5 := by exact_mod_cast hk.2
  exact field_nonlinear hk.1 hw'.le ha t hw₁ hw₂
    (change_weight hL n ⟨base_le gp k,hw.trans hβ.2⟩ hw hβ.2 hx t)
    ((nonlin_smooth gp n _ hx).of_le h₁) hb hc hl hi
    (fun j _ hj => ho n _ _ hx j (hj.trans hk.2))
    (nonlinear_direction gp n hx _)

end FoldExit.Inner
