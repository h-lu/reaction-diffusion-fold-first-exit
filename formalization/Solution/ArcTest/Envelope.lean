module

public import Solution.Boundary.SmallEntries

@[expose] public section

/-! # A maximum principle for two differentiable barriers on a quarter period -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.ArcTest

set_option autoImplicit false

variable {f g u v y z A V H D M P F G : ℝ → ℝ}
  {s t x a b c d k l r ε δ α β σ η : ℝ}

abbrev stop := Real.pi / 2

lemma stop_range : stop ∈ Icc (1:ℝ) 2 :=
  ⟨by unfold stop; linarith [Real.two_le_pi],by unfold stop; linarith [Real.pi_le_four]⟩

lemma stop_pos : 0 < stop := one_pos.trans_le stop_range.1

lemma moves_right (hx : x < stop) (hf : HasDerivAt f a x) (ha : 0 < a) :
    ∃ t ∈ Ioo x stop, f x < f t := by
  have ht' : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 (stop-x) := Ioo_mem_nhdsGT (sub_pos.mpr hx)
  obtain ⟨t,ht,hp⟩ := (ht'.and (hf.tendsto_slope_zero_right.eventually (lt_mem_nhds ha))).exists
  refine ⟨x+t,⟨lt_add_of_pos_right _ ht.1,by linarith only [ht.2]⟩,?_⟩
  rw [smul_eq_mul] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (inv_pos.mpr ht.1).le)

def grows (f g : ℝ → ℝ) :=
  ∀ x ∈ Ioo 0 stop, -(1/64:ℝ) ≤ f x → g x ≤ f x → ∃ a > (0:ℝ), HasDerivAt f a x

lemma incompatible (hf : ContinuousOn f (Ioc 0 stop)) (hg : ContinuousOn g (Ioc 0 stop))
    (h₀ : Tendsto f (𝓝[>] 0) (𝓝 0))
    (h₁ : f stop < -(1/64:ℝ)) (h₂ : g stop < -(1/64:ℝ))
    (h₃ : grows f g) (h₄ : grows g f) : False := by
  have hs₀ : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 stop := Ioo_mem_nhdsGT stop_pos
  obtain ⟨s,hs,hs'⟩ := (hs₀.and
      (h₀.eventually (lt_mem_nhds (show -(1/64:ℝ) < 0 by norm_num)))).exists
  have hc : ContinuousOn (fun x => max (f x) (g x)) (Icc s stop) :=
    (hf.sup hg).mono (Icc_subset_Ioc_left hs.1)
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s,left_mem_Icc.mpr hs.2.le⟩ hc
  have hd : -(1/64:ℝ) ≤ max (f x) (g x) :=
    hs'.le.trans ((le_max_left _ _).trans (hmax (left_mem_Icc.mpr hs.2.le)))
  have hx' : x ∈ Ioo 0 stop := by
    refine ⟨hs.1.trans_le hx.1,hx.2.lt_of_ne ?_⟩
    rintro rfl
    exact (max_lt h₁ h₂).not_ge hd
  rcases le_total (g x) (f x) with h|h
  · rw [max_eq_left h] at hd
    obtain ⟨_,ha,hd'⟩ := h₃ x hx' hd h
    obtain ⟨t,ht,hlt⟩ := moves_right hx'.2 hd' ha
    have he : max (f t) (g t) ≤ max (f x) (g x) := hmax ⟨hx.1.trans ht.1.le,ht.2.le⟩
    rw [max_eq_left h] at he
    exact hlt.not_ge ((le_max_left _ _).trans he)
  rw [max_eq_right h] at hd
  obtain ⟨_,ha,hd'⟩ := h₄ x hx' hd h
  obtain ⟨t,ht,hlt⟩ := moves_right hx'.2 hd' ha
  have he : max (f t) (g t) ≤ max (f x) (g x) := hmax ⟨hx.1.trans ht.1.le,ht.2.le⟩
  rw [max_eq_right h] at he
  exact hlt.not_ge ((le_max_right _ _).trans he)

end FoldExit.ArcTest
