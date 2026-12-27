module

public import Solution.Incoming.ActualPole

public section

/-! # Comparison of the two displacements from any late starting time -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box}
    {S : StripData ip D B.b} {J : LagRates} {q₀ e s t k N : ℝ}
    {n : ℕ} {x : Input} {z : Contact} {r : Run} {A : OperatorWindow ip}
    {I : X} {P : ℝ → X} {M L a d : ℝ}

lemma Entry.late_difference (h : Entry S J q₀ n e x z r) (C : LagConstants ip D J S.I S.Y)
    (A : OperatorWindow ip) (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (hL : GraphRemainder ip L) (hM : UniformPath ip B.b M)
    (he : e < ip.R_inc) (hs : B.b/4 ≤ s) (hst : s ≤ t)
    (ht : t ≤ z.T - max C.M (4*C.K/B.ρ)*η e^2)
    {H : ℝ} (hi : ‖I‖ ≤ H) (hm : mild p n 1 0 (Ico 0 z.T) I (variationSource ip n z P) P) :
    ‖normalized r z e t-P t‖ ≤ ‖normalized r z e s-P s‖ +
      tailBound (actualRegular A C B.b L M + regularFactor A J B.b M H) (2*psiSize A M)
        (actualFactor A C B.b L * e) (z.T-s) (z.T-t) := by
  have h₁ : t < z.T := by
    have h₂ := one_pos.trans_le (C.hM.trans (le_max_left _ (4*C.K/B.ρ)))
    have h₃ : 0 < η e := Real.rpow_pos_of_pos h.he.1 _
    exact ht.trans_lt (sub_lt_self _ (mul_pos h₂ (sq_pos_of_pos h₃)))
  have h₂ := (div_le_iff₀' h.he.1).mpr (ht.trans (h.separation C le_rfl).le)
  have h₃ := (div_nonneg h.hb.1.le (by norm_num : (0:ℝ) ≤ 4)).trans hs
  have h₄ := h.normalized_mild h₁.le h₂
  have h₅ := mild_restrict_right zero_le_one h₃ hst h₄
  have h₆ := restart hm h₃ hst h₁
  have ha := actualRegular_pos A C h.hb.1 hL.pos.le hM.pos
  have hb := regularFactor_nonneg A J B.b hM.pos ((norm_nonneg _).trans hi)
  have hr := mul_pos (actualFactor_pos A C h.hb.1 hL.pos.le) h.he.1
  have hq := fun (d : ℝ) (hd : 0 ≤ d) => h.red.heat_residue hc A (hM.terminal h.red h.hb.1) h.tube.k hd
  refine regularized_difference hst h₁ ((sub_le_self _ h₃).trans h.time)
    (show 0 ≤ psiSize A M from Real.sqrt_nonneg _) ha.le hb hr.le h₅ h₆
    hq ?_ ?_
  · exact fun y hy => h.actual_pole C A hc hL hM he ⟨hs.trans hy.1,hy.2.trans ht⟩
  · exact fun y hy => hM.regular_bound A h.red hc h.tube h.hb h.time hi hm y
      ⟨hs.trans hy.1,hy.2.trans_lt h₁⟩

lemma log_half_mono (hd : 0 < d) (_ha : a ≤ 1) (hda : d ≤ a) :
    Real.sqrt d * logWeight d ≤ 3 * Real.sqrt a * logWeight a := by
  have ha' := hd.trans_le hda
  have h := sqrt_log_bound (div_pos hd ha') ((div_le_one ha').mpr hda)
  rw [Real.sqrt_div hd.le,Real.log_div hd.ne' ha'.ne',div_mul_eq_mul_div,
    div_le_iff₀ (Real.sqrt_pos.mpr ha')] at h
  have h₁ : |Real.log d| ≤ |Real.log d-Real.log a|+|Real.log a| :=
    by simpa only [sub_add_cancel] using abs_add_le (Real.log d-Real.log a) (Real.log a)
  unfold logWeight
  linarith only [h,mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg d),
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hda) (abs_nonneg (Real.log a)),
    mul_nonneg (Real.sqrt_nonneg a) (abs_nonneg (Real.log a)),Real.sqrt_nonneg a]

end FoldExit.Incoming
