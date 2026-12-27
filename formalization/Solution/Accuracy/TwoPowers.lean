module

public import Solution.Accuracy.SumTests

public section

/-! # The two power criteria including all signs of the second exponent -/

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

lemma power_tolerance (he : Tendsto e atTop (𝓝[>] 0)) (hg : 0 < γ) :
    Tendsto (fun i => e i^γ) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  have hc : ContinuousAt (fun ε : ℝ => ε^γ) 0 := Real.continuousAt_rpow_const _ _ (Or.inr hg.le)
  have ht := hc.tendsto.comp (he.mono_right nhdsWithin_le_nhds)
  rw [Real.zero_rpow hg.ne'] at ht
  exact ⟨ht,(he.eventually self_mem_nhdsWithin).mono fun _ hi => Real.rpow_pos_of_pos hi _⟩

lemma resolution_quotient (p : Model) (n d : ℕ) (γ : ℝ) (hε : 0 < ε) :
    resolution p n d ε/ε^γ =
      quotient p n (p.h+d+1) γ ε+quotient p n (p.h+1) (γ-1) ε := by
  have hp := q_pos p n
  have ht := Real.rpow_pos_of_pos hε γ
  rw [resolution,rate,quotient,quotient,Real.rpow_sub hε,Real.rpow_one]
  field_simp

lemma rank_min (p : Model) (n d : ℕ) (γ ε : ℝ) :
    rankProduct p n d γ ε =
      min (factor n (p.h+d+1) γ ε) (factor n (p.h+1) (γ-1) ε) := by
  simp [rankProduct,factor]

lemma below_congr (h : a =ᶠ[atTop] b) : belowConstant a ↔ belowConstant b := by
  unfold belowConstant
  exact exists_congr fun _ => and_congr_right fun _ => eventually_congr
    (h.mono fun _ hi => by rw [hi])

theorem power_tests (hL : 0 < p.L) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0)) (hg : 0 < γ) (d : ℕ) :
    let R := fun i => resolution p (N i) d (e i)
    let P := fun i => rankProduct p (N i) d γ (e i)
    (Tendsto (fun i => R i/(e i)^γ) atTop (𝓝 0) ↔ Tendsto P atTop atTop) ∧
    (boundedRatio R (fun i => (e i)^γ) ↔ aboveZero P) := by
  intro R P
  have h₁ := rank_test hL (Nat.succ_pos (p.h+d)) hn he γ
  have h₂ := rank_test hL (Nat.succ_pos p.h) hn he (γ-1)
  have ha := h₁.bounds.mono fun _ hi => hi.2.1
  have hb := h₂.bounds.mono fun _ hi => hi.2.1
  have hq : (fun i => R i/(e i)^γ) =ᶠ[atTop] (fun i =>
      quotient p (N i) (p.h+d+1) γ (e i)+quotient p (N i) (p.h+1) (γ-1) (e i)) :=
    (he.eventually self_mem_nhdsWithin).mono fun _ hi => resolution_quotient _ _ _ _ hi
  have hp : P = (fun i => min (factor (N i) (p.h+d+1) γ (e i))
      (factor (N i) (p.h+1) (γ-1) (e i))) := funext fun _ => rank_min _ _ _ _ _
  rw [hp,tendsto_congr' hq,minimum_large,sum_zero ha hb,h₁.zero,h₂.zero,
    bounded_quotient (power_tolerance he hg),below_congr hq,sum_bounded ha hb,
    minimum_above,h₁.bounded,h₂.bounded]
  exact ⟨Iff.rfl,Iff.rfl⟩

end FoldExit.Accuracy
