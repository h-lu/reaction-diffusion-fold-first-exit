module

public import Solution.Outgoing.StableDecay

public section

/-! # Dependence of the stable field on its starting time -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {p : Model} {n : ℕ} {A : ℝ → X →L[ℝ] X} {s t T C : ℝ} {u v : X}
    {y z f : ℝ → X}

lemma StableFlow.difference (h : StableFlow p n A) (hs : s ≤ 0)
    (hy : mild p n 1 s (Icc s 0) u (fun x => A x (y x)) y)
    (hz : mild p n 1 s (Icc s 0) v (fun x => A x (z x)) z) :
    mild p n 1 s (Icc s 0) (u-v) (fun x => A x (y x-z x)) (fun x => y x-z x) := by
  have hc : ContinuousOn A (Icc s 0) := h.continuous.mono Icc_subset_Iic_self
  have he : u-v = y s-z s := by rw [hy.1,hz.1]
  rw [he]
  refine mild_of_hasDerivAt_lap hs (hy.2.1.sub hz.2.1)
    (hc.clm_apply (hy.2.1.sub hz.2.1)) ?_ ?_
  · intro t ht
    rw [Pi.sub_apply,← projCLM_eq_proj,map_sub,projCLM_eq_proj,projCLM_eq_proj,
      (hy.2.2 t ht).1,(hz.2.2 t ht).1]
  intro t ht j
  have h₁ := hasDerivAt_coord_mild hy (hc.clm_apply hy.2.1) ht j
  have h₂ := hasDerivAt_coord_mild hz (hc.clm_apply hz.2.1) ht j
  simp only [map_sub,lp.coeFn_sub,Pi.sub_apply]
  exact (h₁.sub h₂).congr_deriv (by ring)

lemma StableFlow.compare (h : StableFlow p n A) (ht : t ≤ 0)
    (hy : mild p n 1 s (Icc s 0) u (fun x => A x (y x)) y)
    (hz : mild p n 1 t (Icc t 0) v (fun x => A x (z x)) z)
    (hu : avg u = 0) (hv : avg v = 0) (hst : s ≤ t) :
    ‖y 0 - z 0‖ ≤ ‖y t - v‖ := by
  have hd := h.difference ht (mild_restrict_right zero_le_one hst ht hy) hz
  have hm : avg (y t-v) = 0 := by
    change avg (y t)-avg v = 0
    rw [h.average hu hy ⟨hst,ht⟩,hv,sub_self]
  have hl := h.decay hm hd (right_mem_Icc.mpr ht)
  exact hl.trans (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos h.gap).le) (sub_nonneg.mpr ht))))

lemma StableFlow.short (h : StableFlow p n A)
    (hy : mild p n 1 s (Icc s 0) u (fun x => A x (y x)) y)
    (hu : avg u = 0) (ht : t ∈ Icc s 0) :
    ‖y t - heat p (t-s) u‖ ≤ (t-s)*(μ p 1/2*‖u‖) := by
  obtain ⟨_,_,he⟩ := hy.2.2 t ht
  simp only [one_mul] at he
  rw [he,add_sub_cancel_left]
  have hg := (half_pos h.gap).le
  have h₁ : ∀ x ∈ Ioc s t, ‖heat p (t-x) (A x (y x))‖ ≤ μ p 1/2*‖u‖ := by
    intro x hx
    have hx' := hx.2.trans ht.2
    have h₂ := h.decay hu hy ⟨hx.1.le,hx'⟩
    refine (norm_heat_le _ (sub_nonneg.mpr hx.2) _).trans (((A x).le_opNorm _).trans
      (mul_le_mul (h.bound x hx') (h₂.trans ?_) (norm_nonneg _) hg))
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg) (sub_nonneg.mpr hx.1.le)))
  refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ h₁)
    intervalIntegrable_const).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]

end FoldExit.Outgoing
