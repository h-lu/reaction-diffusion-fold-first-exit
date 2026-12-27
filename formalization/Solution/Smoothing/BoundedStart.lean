module

public import Solution.Smoothing.DiffusionGain

public section

/-! # Control up to the entrance and after one diffusion unit -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Smoothing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}

lemma Gain.from_initial (hl : Gain L) (hd : 0 < d) (ht : s ≤ t)
    (h' : d*(t-s) ≤ 1) (hm : 0 ≤ M)
    (h : mild p n d s (Icc s t) w f u) (hf : ContinuousOn f (Icc s t))
    (hb : ∀ x ∈ Icc s t, Sob p k (f x) (d*M)) (hw : Sob p (k+1) w A) :
    Sob p (k+1) (u t) (A + L*(3*M)) := by
  have hL := hl.1
  rcases ht.eq_or_lt with rfl|hlt
  · rw [h.1]
    exact hw.mono (le_add_of_nonneg_right (by positivity))
  have hz : Sob p k 0 0 := by
    exact ⟨le_rfl,fun N => by simp [weights]⟩
  have he := hl.2 hd hlt h' hm (forced_mild hd.le ht h) hf hb hz
  rw [mul_zero,zero_add] at he
  have hs := sob_heat hw (mul_nonneg hd.le (sub_nonneg.mpr ht))
  simpa only [add_sub_cancel] using sob_add hs he

lemma Gain.bounded (hl : Gain L) (hd : 0 < d) (ht : t ∈ Icc 0 T) (hm : 0 ≤ M)
    (h : mild p n d 0 (Icc 0 T) w f u) (hf : ContinuousOn f (Icc 0 T))
    (hb : ∀ x ∈ Icc 0 T, Sob p k (f x) (d*M)) (hw : Sob p (k+1) w A)
    (hu : ∀ x ∈ Icc 0 T, Sob p k (u x) C) :
    Sob p (k+1) (u t) (A + L*(2*C + 3*M)) := by
  have hL := hl.1
  have hC := (hu t ht).nn
  have ha := hw.nn
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hh := mild_mono h hsub
  by_cases hs : d*t ≤ 1
  · have h' := hl.from_initial hd ht.1 (by rwa [sub_zero]) hm hh (hf.mono hsub)
      (fun x hx => hb x (hsub hx)) hw
    exact h'.mono (add_le_add_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) hL.le) _)
  let s := t-1/d
  have hs₀ : 0 ≤ s := sub_nonneg.mpr ((div_le_iff₀' hd).mpr (not_le.mp hs).le)
  have hst : s < t := sub_lt_self t (by positivity)
  have he : d*(t-s) = 1 := by unfold s; rw [sub_sub_cancel,mul_div_cancel₀ _ hd.ne']
  have hi : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs₀ ht.2
  have h' := hl.2 hd hst he.le hm (mild_restrict_right hd.le hs₀ hst.le hh)
    (hf.mono hi) (fun x hx => hb x (hi hx)) (hu s (hi (left_mem_Icc.mpr hst.le)))
  rw [he,diffusionFactor,Real.one_rpow,show (1:ℝ)+1=2 by norm_num] at h'
  exact h'.mono (le_add_of_nonneg_left ha)

end FoldExit.Smoothing
