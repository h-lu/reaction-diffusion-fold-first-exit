module

public import Solution.Incoming.PoleTail

@[expose] public section

/-! # Propagation after subtracting the logarithmic primitive -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {n : ℕ} {s t u T L M B R d : ℝ} {a q : X} {P f : ℝ → X}

def regularized (T : ℝ) (q : X) (P : ℝ → X) (t : ℝ) :=
  P t - Real.log (T-t) • q

lemma compensated_step (hst : s ≤ t) (ht : t < T)
    (hm : mild p n 1 s (Icc s t) (P s) f P) :
    regularized T q P t - (heat p (t-s) (P s) - Real.log (T-s) • q) =
      ∫ x in s..t, compensated p T q f t x := by
  obtain ⟨_,hi,heq⟩ := hm.2.2 t (right_mem_Icc.mpr hst)
  simp only [one_mul] at hi heq
  obtain ⟨hj,hj'⟩ := pole_weight hst ht
  have hk : IntervalIntegrable (fun x => (T-x)⁻¹ • q) volume s t :=
    hj.smul_continuousOn continuousOn_const
  unfold regularized compensated
  rw [heq,intervalIntegral.integral_add hi hk,intervalIntegral.integral_smul_const,hj',sub_smul]
  abel

lemma restart (hm : mild p n 1 0 (Ico 0 T) a f P)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) :
    mild p n 1 s (Icc s t) (P s) f P :=
  mild_restrict_right zero_le_one hs hst
    (mild_mono hm (fun _ hx => ⟨hx.1,hx.2.trans_lt ht⟩))

lemma step_bound (hst : s ≤ t) (ht : t < T) (hs : T-s ≤ 1)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hm : mild p n 1 s (Icc s t) (P s) f P)
    (hq : ∀ r, 0 ≤ r → ‖heat p r q - q‖ ≤ Real.sqrt r * B)
    (hf : ∀ x ∈ Icc s t, ‖f x + (T-x)⁻¹ • q‖ ≤ L * logWeight (T-x) / Real.sqrt (T-x) +
      R * (T-x)^(-(5/2:ℝ))) :
    ‖regularized T q P t - (heat p (t-s) (P s) - Real.log (T-s) • q)‖ ≤
      tailBound L B R (T-s) (T-t) := by
  rw [compensated_step hst ht hm]
  exact compensated_integral hst ht hs hB hL hR hq hf

lemma regularized_difference {f' P' : ℝ → X} {L' : ℝ}
    (hst : s ≤ t) (ht : t < T) (hs : T-s ≤ 1)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hL' : 0 ≤ L') (hR : 0 ≤ R)
    (hm : mild p n 1 s (Icc s t) (P s) f P)
    (hm' : mild p n 1 s (Icc s t) (P' s) f' P')
    (hq : ∀ r, 0 ≤ r → ‖heat p r q - q‖ ≤ Real.sqrt r * B)
    (hf : ∀ x ∈ Icc s t, ‖f x + (T-x)⁻¹ • q‖ ≤ L * logWeight (T-x) / Real.sqrt (T-x) +
      R * (T-x)^(-(5/2:ℝ)))
    (hf' : ∀ x ∈ Icc s t, ‖f' x + (T-x)⁻¹ • q‖ ≤ L' * logWeight (T-x) / Real.sqrt (T-x)) :
    ‖P t-P' t‖ ≤ ‖P s-P' s‖ + tailBound (L+L') (2*B) R (T-s) (T-t) := by
  have ha := step_bound hst ht hs hB hL hR hm hq hf
  have hb := step_bound hst ht hs hB hL' (le_refl 0) hm' hq
    (by simpa only [zero_mul,add_zero] using hf')
  let Y := fun y => heat p (t-s) y - Real.log (T-s) • q
  have hc : ‖Y (P s)-Y (P' s)‖ ≤ ‖P s-P' s‖ := by
    unfold Y
    rw [sub_sub_sub_cancel_right]
    exact heat_difference _ (sub_nonneg.mpr hst) _ _
  have hd := (norm_sub_le_norm_sub_add_norm_sub (regularized T q P t) (Y (P s))
    (regularized T q P' t)).trans (add_le_add ha
      ((norm_sub_le_norm_sub_add_norm_sub _ (Y (P' s)) _).trans
        (add_le_add hc ((norm_sub_rev _ _).le.trans hb))))
  simp only [regularized,sub_sub_sub_cancel_right] at hd
  exact hd.trans_eq (by unfold tailBound; ring)

end FoldExit.Incoming
