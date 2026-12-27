module

public import Solution.Incoming.HeatWeight

public section

/-! # A linear mild inequality with a zero-order residual -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {n : ℕ} {s t T L M : ℝ} {a : X} {u f : ℝ → X}

lemma half_gronwall {g : ℝ → ℝ} (hst : s ≤ t) (ht : t < T) (hs : T-s ≤ 1)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hg : ContinuousOn g (Icc s t))
    (hb : ∀ y ∈ Icc s t, g y ≤ M +
      ∫ x in s..y, L * (Real.sqrt (T-x))⁻¹ * g x) :
    g t ≤ Real.exp (2*L) * M := by
  have hc : ContinuousOn (fun x => L * (Real.sqrt (T-x))⁻¹) (Icc s t) :=
    continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id' _)).sqrt.inv₀
      fun _ hx => (Real.sqrt_pos.mpr (sub_pos.mpr (hx.2.trans_lt ht))).ne')
  have h := gronwall_var_kernel (g := fun _ => 0) (A := M) hst hg continuousOn_const hc
    (fun _ _ => by positivity) (fun y hy => by simpa using hb y hy) t (right_mem_Icc.mpr hst)
  simp only [mul_zero,intervalIntegral.integral_zero,add_zero,
    intervalIntegral.integral_const_mul,(half_weight hst ht.le).2] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hM)
  linarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hs) hL,
    mul_nonneg hL (Real.sqrt_nonneg (T-t))]

lemma heat_gronwall (hst : s ≤ t) (ht : t < T) (hs : T-s ≤ 1)
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hm : mild p n 1 s (Icc s t) a f u)
    (hb : ∀ x ∈ Icc s t, ∃ b, ‖b‖ ≤ L * (Real.sqrt (T-x))⁻¹ * ‖u x‖ ∧
      spatial p 0 (f x - b) ≤ M) :
    ‖u t‖ ≤ Real.exp (2*L) * (‖a‖ + 4*M) := by
  apply half_gronwall hst ht hs hL (by positivity) hm.2.1.norm
  intro y hy
  have hsub : Icc s y ⊆ Icc s t := Icc_subset_Icc_right hy.2
  have hc : ContinuousOn (fun x => L * (Real.sqrt (T-x))⁻¹ * ‖u x‖) (Icc s y) :=
    (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id' _)).sqrt.inv₀
      fun _ hx => (Real.sqrt_pos.mpr (sub_pos.mpr ((hsub hx).2.trans_lt ht))).ne')).mul
        (hm.2.1.norm.mono hsub)
  have he := (hm.2.2 y hy).2.2
  simp only [one_mul] at he
  have h1 := (sub_le_sub_right (hy.2.trans ht.le) s).trans hs
  rw [he,add_assoc]
  refine (norm_add_le _ _).trans (add_le_add (norm_heat_le p (sub_nonneg.mpr hy.1) _)
    (integrate_half_weight hy.1 h1 hM hc ?_))
  intro x hx
  obtain ⟨b,hb',he'⟩ := hb x (hsub (Ioo_subset_Icc_self hx))
  have hp := sub_pos.mpr hx.2
  have h2 := (sub_le_sub_left hx.1.le y).trans h1
  have heq : heat p (y-x) (f x) = heat p (y-x) (f x - b) + heat p (y-x) b := by
    simp only [← heatCLM_eq_heat p (y-x) hp.le,map_sub,sub_add_cancel]
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add ((heat_half_weight p _ hp h2).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' (by norm_num)) (by positivity)))
    ((norm_heat_le p hp.le _).trans hb'))

end FoldExit.Incoming
