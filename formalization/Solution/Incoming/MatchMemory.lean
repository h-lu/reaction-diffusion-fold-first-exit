module

public import Solution.Incoming.MemoryScale

@[expose] public section

/-! # The initial matching error in the first spatial norm -/

noncomputable section
open Set MeasureTheory Filter Topology
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

def matchUnit (e : ℝ) := e ^ (1/16 : ℝ)
def matchTime (e : ℝ) := matchUnit e ^ 4

lemma matchUnit_pos {e : ℝ} (he : 0 < e) : 0 < matchUnit e := Real.rpow_pos_of_pos he _

lemma matchTime_eq {e : ℝ} (he : 0 < e) : matchTime e = e ^ (1/4:ℝ) := by
  rw [matchTime,matchUnit,← Real.rpow_mul_natCast he.le]
  norm_num

lemma match_scale {d : ℝ} (hd : 0 < d) : ∀ᶠ e : ℝ in 𝓝[>] 0,
    MatchScale e (matchTime e/e) (matchUnit e) ∧ matchTime e ≤ d := by
  have h0 : ContinuousAt matchUnit 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
  have hl : Tendsto matchUnit (𝓝[>] 0) (𝓝 0) := by
    have hh : matchUnit 0 = 0 := Real.zero_rpow (by norm_num)
    simpa only [hh] using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have ht : Tendsto matchTime (𝓝[>] 0) (𝓝 0) := by unfold matchTime; simpa using hl.pow 4
  filter_upwards [self_mem_nhdsWithin,hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    ht.eventually (gt_mem_nhds hd)] with e he h₁ h₂
  change 0 < e at he
  refine ⟨⟨matchUnit_pos he,le_of_lt h₁,?_,mul_div_cancel₀ _ he.ne'⟩,le_of_lt h₂⟩
  rw [matchUnit,← Real.rpow_mul_natCast he.le]
  norm_num

def matchBound (c M B C : ℝ) := 2*C + 2*M + 2*(24/c^4/c*M) + B

theorem MatchScale.integrated {p : Model} {e t x c M B C : ℝ} (h : MatchScale e t x)
    {f m : ℝ → X} (hc : 0 < c) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hi : IntervalIntegrable (fun s => heat p (e*t-e*s) (f s)) volume 0 t)
    (hmi : IntegrableOn m (Ici 0))
    (hm : ∀ s ≥ 0, ‖m s‖ ≤ Real.exp (-c*s)*M)
    (hf : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ Real.exp (-c*s)*M + B*e)
    (hd : ∀ s ∈ Icc 0 x⁻¹, spatial p 0 (f s-m s) ≤ C*x^7) :
    ‖(∫ s in (0:ℝ)..t, heat p (e*t-e*s) (f s)) - heat p (e*t) (∫ s in Ici 0, m s)‖ ≤
      matchBound c M B C * x^4 := by
  have hx := h.pos
  have he := h.parameter_pos
  have ht := (inv_pos.mpr hx).le.trans h.window
  have hδ := (inv_pos.mpr hx).le
  refine (propagated_memory p hc hM (mul_nonneg hB he.le) hδ h.window (mul_nonneg he.le ht)
    hi hmi hm (D := (2*C+2*M)*x^5) ?_ ?_).trans ?_
  · intro s hs
    exact (norm_heat_le p (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hs.2 he.le)) _).trans
      (hf s ⟨hδ.trans hs.1,hs.2⟩)
  · intro s hs
    exact h.propagate p hs ((hm _ hs.1).trans (mul_le_of_le_one_left hM
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hs.1))))
      (hd _ hs)
  have ha := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (exp_fourth hc hx) hc.le) hM
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha
    (by norm_num : (0:ℝ)≤2))) le_rfl).trans_eq ?_
  rw [show t*(B*e) = B*x^4 by rw [← h.time]; ring]
  unfold matchBound
  field_simp

end FoldExit.Incoming
