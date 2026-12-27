module

public import Solution.Outgoing.OutgoingTaylor

public section

/-! # Positive quadratic lower bound up to a fixed observation section -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {a b c k d z m C H : ℝ} {f : ℝ → ℝ} {S : ℝ → X}

lemma quadratic_error (hC : 0 ≤ C) (hz : z ∈ Icc (0:ℝ) d)
    {u : ℝ} (hr : |u-k*z^2-c*z^3| ≤ C*z^4) :
    |u-k*z^2| ≤ (|c|+C*d)*z^3 := by
  have hp := hz.1
  have hs := abs_add_le (u-k*z^2-c*z^3) (c*z^3)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (pow_nonneg hp _)] at hs
  refine hs.trans ((add_le_add hr le_rfl).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hz.2 (mul_nonneg hC (pow_nonneg hp 3))]

lemma quadratic_lower (hd : 0 < d) (hk : 0 < k) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc 0 d)) (hp : ∀ z ∈ Ioc 0 d, 0 < f z)
    (he : ∀ z ∈ Icc 0 d, |f z-k*z^2| ≤ C*z^3) :
    ∃ m > (0:ℝ), ∀ z ∈ Ioc 0 d, m*z^2 ≤ f z := by
  let δ := min d (k/(2*(C+1)))
  have hδ : 0 < δ := lt_min hd (by positivity)
  have hδ' : δ ≤ d := min_le_left _ _
  have hs : δ*(2*(C+1)) ≤ k := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hmem : Icc δ d ⊆ Ioc 0 d := fun _ hx => ⟨hδ.trans_le hx.1,hx.2⟩
  obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hδ')
    (hf.mono (hmem.trans Ioc_subset_Icc_self))
  have h₁ := hp r (hmem hr)
  have h₂ := sq_pos_of_pos hd
  refine ⟨min (k/2) (f r/d^2),lt_min (half_pos hk) (div_pos h₁ h₂),?_⟩
  intro z hz
  rcases le_total z δ with h|h
  · have hl : C*z ≤ k/2 := by
      linarith only [hδ,hs,mul_le_mul_of_nonneg_left h hC]
    have h₃ := (abs_le.mp (he z (Ioc_subset_Icc_self hz))).1
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg z)).trans ?_
    linarith only [h₃,mul_le_mul_of_nonneg_right hl (sq_nonneg z)]
  exact ((mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ hz.1.le hz.2 2)
    (sq_nonneg _) (div_nonneg h₁.le h₂.le)).trans_eq (div_mul_cancel₀ _ h₂.ne')).trans
      (hmin ⟨h,hz.2⟩)

end FoldExit.Outgoing
