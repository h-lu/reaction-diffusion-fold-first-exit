module

public import Solution.Incoming.LogBound

public section

/-! # Heat evolution of the finite part -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {n : ℕ}

lemma heat_from_left {s T : ℝ} {v : X} (p : Model) (hst : s < T) :
    Tendsto (fun d => heat p (T-d-s) v) (𝓝[>] (0:ℝ)) (𝓝 (heat p (T-s) v)) := by
  have ht : Tendsto (fun d => T-d-s) (𝓝[>] (0:ℝ)) (𝓝 (T-s)) := by
    have hh : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [sub_zero] using (hh.const_sub T).sub_const s
  exact ((continuousOn_heat p v).continuousAt
    (Ici_mem_nhds (sub_pos.mpr hst))).tendsto.comp ht

lemma finite_part_step {s T B L : ℝ} {a q y : X} {f P : ℝ → X}
    (hs : 0 ≤ s) (ht : s < T) (hs' : T-s ≤ 1)
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hm : mild p n 1 0 (Ico 0 T) a f P)
    (hq : ∀ r, 0 ≤ r → ‖heat p r q - q‖ ≤ Real.sqrt r * B)
    (hf : ∀ x ∈ Ico s T, ‖f x + (T-x)⁻¹ • q‖ ≤ L * logWeight (T-x) / Real.sqrt (T-x))
    (hy : Tendsto (fun r => P (T-r) - Real.log r • q) (𝓝[>] 0) (𝓝 y)) :
    ‖y - (heat p (T-s) (P s) - Real.log (T-s) • q)‖ ≤
      6*(L+B)*Real.sqrt (T-s)*logWeight (T-s) := by
  refine le_of_tendsto (hy.sub ((heat_from_left (v := P s) p ht).sub_const
    (Real.log (T-s) • q))).norm ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht)] with r hr
  have h := sub_lt_self T hr.1
  have hst : s ≤ T-r := by linarith only [hr.2]
  have hi := step_bound hst h hs' hB hL (le_refl 0) (restart hm hs hst h) hq (by
    intro x hx
    simpa only [zero_mul,add_zero] using hf x ⟨hx.1,hx.2.trans_lt h⟩)
  simp only [regularized,sub_sub_cancel,tailBound,zero_mul,add_zero] at hi
  exact hi

lemma finite_part_heat {s T B L F : ℝ} {q y : X} {P : ℝ → X} (ht : s ≤ T)
    (hq : ‖heat p (T-s) q - q‖ ≤ Real.sqrt (T-s)*B)
    (h₁ : ‖regularized T q P s-y‖ ≤ F*Real.sqrt (T-s)*logWeight (T-s))
    (h₂ : ‖y - (heat p (T-s) (P s) - Real.log (T-s) • q)‖ ≤
      L*Real.sqrt (T-s)*logWeight (T-s)) :
    ‖heat p (T-s) y - y‖ ≤ (F+B+L)*Real.sqrt (T-s)*logWeight (T-s) := by
  let d := T-s
  have hd := sub_nonneg.mpr ht
  have h₃ : ‖heat p d y - heat p d (regularized T q P s)‖ ≤
      F*Real.sqrt d*logWeight d :=
    (heat_difference p hd _ _).trans ((norm_sub_rev _ _).le.trans h₁)
  have h₄ : ‖heat p d (regularized T q P s) - (heat p d (P s)-Real.log d • q)‖ ≤
      B*Real.sqrt d*logWeight d := by
    change ‖heat p d (P s-Real.log d • q) - _‖ ≤ _
    rw [← heatCLM_eq_heat p d hd,map_sub,map_smul,heatCLM_eq_heat,heatCLM_eq_heat,sub_sub_sub_cancel_left,
      ← smul_sub,norm_smul,Real.norm_eq_abs,norm_sub_rev,mul_comm B,mul_comm _ (logWeight d)]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) hq (norm_nonneg _) (logWeight_pos _).le
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (heat p d (P s)-Real.log d • q) _).trans
    ((add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (heat p d (regularized T q P s)) _).trans
      (add_le_add h₃ h₄)) h₂).trans_eq (by unfold d; ring))

end FoldExit.Incoming
