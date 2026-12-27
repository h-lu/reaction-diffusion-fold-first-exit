module

public import Solution.Smoothing.BoundedStart

@[expose] public section

/-! # Moving the start of both mild evolutions into positive slow time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Smoothing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}

def factor (a : ℝ) := (Real.sqrt a)⁻¹

lemma factor_one (ha : a ∈ Ioc (0:ℝ) 1) : 1 ≤ factor a :=
  one_le_inv₀ (Real.sqrt_pos.mpr ha.1) |>.mpr (Real.sqrt_le_one.mpr ha.2)

lemma factor_half (ha : a ∈ Ioc (0:ℝ) 1) : factor (a/2) ≤ 2*factor a := by
  unfold factor
  rw [Real.sqrt_div ha.1.le,inv_div,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by norm_num [Real.sqrt_le_iff]) (by positivity)

lemma diffusion_half (ha : a ∈ Ioc (0:ℝ) 1) : diffusionFactor (a/2) ≤ 3*factor a := by
  rw [diffusionFactor,Real.rpow_neg (half_pos ha.1).le,← Real.sqrt_eq_rpow]
  change 1+factor (a/2) ≤ _
  linarith only [factor_one ha,factor_half ha]

def stepBound (L C M : ℝ) (j : ℕ) := L*(3*C+3*M)*2^j

lemma step_bound (hL : 0 < L) (hc : 0 ≤ C) (hm : 0 ≤ M) (ha : a ∈ Ioc (0:ℝ) 1) (j : ℕ) :
    L*(diffusionFactor (a/2)*(C*factor (a/2)^j) + 3*(M*factor (a/2)^j)) ≤
      stepBound L C M j * factor a^(j+1) := by
  have h₀ := zero_le_one.trans (factor_one ha)
  have hb := mul_le_mul (diffusion_half ha)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (factor_one ⟨half_pos ha.1,(half_le_self ha.1.le).trans ha.2⟩))
      (factor_half ha) j) hc) (by unfold factor; positivity) (by positivity)
  have hx := pow_le_pow_left₀
    (zero_le_one.trans (factor_one ⟨half_pos ha.1,(half_le_self ha.1.le).trans ha.2⟩))
    (factor_half ha) j
  have hy := mul_le_mul (factor_one ha) hx (by unfold factor; positivity) h₀
  rw [one_mul] at hy
  refine (mul_le_mul_of_nonneg_left (add_le_add hb (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hy hm) (by norm_num : (0:ℝ) ≤ 3))) hL.le).trans_eq ?_
  unfold stepBound
  ring

lemma Gain.interior (hl : Gain L) (he : 0 < e) (hd : e ≤ d) (ht : t ∈ Icc 0 T)
    (ha : a ∈ Ioc (0:ℝ) 1) (hat : a ≤ e*t) (hm : 0 ≤ M)
    (h : mild p n d 0 (Icc 0 T) w f u) (hf : ContinuousOn f (Icc 0 T))
    (hb : ∀ x ∈ Icc 0 T, a/2 ≤ e*x → Sob p k (f x) (d*(M*factor (a/2)^j)))
    (hu : ∀ x ∈ Icc 0 T, a/2 ≤ e*x → Sob p k (u x) (C*factor (a/2)^j)) (hc : 0 ≤ C) :
    Sob p (k+1) (u t) (stepBound L C M j * factor a^(j+1)) := by
  have hd' := he.trans_le hd
  let s := t-(a/2)/d
  have hst : s < t := sub_lt_self t (div_pos (half_pos ha.1) hd')
  have hds : d*(t-s) = a/2 := by unfold s; rw [sub_sub_cancel,mul_div_cancel₀ _ hd'.ne']
  have hs : a/2 ≤ e*s := by
    have h' := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hst.le)
    linarith only [hat,hds,h']
  have hs₀ : 0 ≤ s := nonneg_of_mul_nonneg_right ((half_pos ha.1).le.trans hs) he
  have hi : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs₀ ht.2
  have hh := mild_restrict_right hd'.le hs₀ hst.le (mild_mono h (Icc_subset_Icc_right ht.2))
  have hm' : 0 ≤ M*factor (a/2)^j := by unfold factor; positivity
  have h' := hl.2 hd' hst (hds.le.trans ((half_le_self ha.1.le).trans ha.2))
    hm' hh (hf.mono hi) (fun x hx => hb x (hi hx)
      (hs.trans (mul_le_mul_of_nonneg_left hx.1 he.le))) (hu s (hi (left_mem_Icc.mpr hst.le)) hs)
  rw [hds] at h'
  exact h'.mono (step_bound hl.1 hc hm ha j)

end FoldExit.Smoothing
