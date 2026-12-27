module

public import Solution.Smoothing.LiftMild

@[expose] public section

/-! # A uniform gain of one derivative on a unit diffusion interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Smoothing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}

def diffusionFactor (t : ℝ) := 1 + t ^ (-(1/2 : ℝ))

lemma factor_ge (ht : 0 < t) : 1 ≤ diffusionFactor t :=
  le_add_of_nonneg_right (Real.rpow_pos_of_pos ht _).le

lemma forcing_mass (hd : 0 < d) (ht : s < t) (hd' : d*(t-s) ≤ 1) :
    ((t-s) + 2*Real.sqrt (t-s) / Real.sqrt d)*d ≤ 3 := by
  have h := sub_pos.mpr ht
  have he : Real.sqrt (t-s) * Real.sqrt d ≤ 1 := by
    rw [← Real.sqrt_mul h.le,Real.sqrt_le_one,mul_comm]
    exact hd'
  have hi : 2*Real.sqrt (t-s) / Real.sqrt d * d =
      2*(Real.sqrt (t-s) * Real.sqrt d) := by
    rw [div_mul_eq_mul_div,mul_assoc,mul_div_assoc,
      show Real.sqrt (t-s)*d / Real.sqrt d = Real.sqrt (t-s) * Real.sqrt d by
        rw [div_eq_iff (Real.sqrt_pos.mpr hd).ne',mul_assoc,Real.mul_self_sqrt hd.le]]
  rw [add_mul,hi]
  linarith only [he,hd']

def Gain (L : ℝ) : Prop := 0 < L ∧
  ∀ {p : Model} {k n : ℕ} {d s t A M : ℝ} {w : X} {u f : ℝ → X},
    0 < d → s < t → d*(t-s) ≤ 1 → 0 ≤ M →
    mild p n d s (Icc s t) w f u → ContinuousOn f (Icc s t) →
    (∀ x ∈ Icc s t, Sob p k (f x) (d*M)) → Sob p k w A →
    Sob p (k+1) (u t) (L*(diffusionFactor (d*(t-s))*A + 3*M))

lemma gain_exists : ∃ L, Gain L := by
  obtain ⟨L,hL,hl⟩ := mild_normS2_bound
  refine ⟨L,hL,?_⟩
  intro p k n d s t A M w u f hd ht h' hm h hf hb hw
  apply of_lift_extra
  intro N
  obtain ⟨ha,ha'⟩ := hl hd ht (mul_nonneg hd.le hm) (lifted_mild hd.le h N k)
    ((lift p N k).continuous.comp_continuousOn hf)
    (fun x hx => lift_bound (hb x hx) N) t (right_mem_Ioc.mpr ht)
  rw [sob_iff]
  rw [Nat.cast_one,show (1:ℝ)+1=2 by norm_num]
  refine ⟨by simpa only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one] using ha,ha'.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hL.le)⟩
  · have hu := zero_le_one.trans (factor_ge (mul_pos hd (sub_pos.mpr ht)))
    exact mul_le_mul_of_nonneg_left (lift_bound hw N) hu
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (forcing_mass hd ht h') hm

end FoldExit.Smoothing
