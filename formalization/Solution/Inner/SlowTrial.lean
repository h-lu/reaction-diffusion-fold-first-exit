module

public import Solution.Inner.VelocityHeat

public section

/-! # Error accounting for an integrated approximation to the slow field -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {n : ℕ} {s t a b x D B M : ℝ} {v V w q : X}
    {f g u P : ℝ → X} {c h : ℝ → ℝ}

lemma heat_force {F G R : X} {K L : ℝ} (ha : 0 ≤ a)
    (hv : ‖heat p a V-V‖ ≤ B) (hw : ‖heat p a R-R‖ ≤ K)
    (hf : ‖F-G-R‖ ≤ L) :
    ‖heat p a (V-G+F)-(V+R)‖ ≤ B+K+L := by
  have h₁ : heat p a (V-G+F)-(V+R) = (heat p a V-V)+(heat p a R-R)+heat p a (F-G-R) := by
    simp only [← heatCLM_eq_heat p a ha,map_add,map_sub]
    abel
  rw [h₁]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hv hw)) ((norm_heat_le p ha _).trans hf))

lemma heat_trial {e l T : ℝ} {z : X} {K L : ℝ} (ha : 0 ≤ a)
    (hv : ‖heat p a V-V‖ ≤ B) (hw : ‖heat p a w-w‖ ≤ K)
    (hq : ‖heat p a q-q‖ ≤ L) (he : 0 < e)
    (hz : z = (s-T) • V + e • (w+l • q)) :
    ‖heat p a z-z‖ ≤ |s-T| * B + e*(K+|l| * L) := by
  have h₁ : heat p a z-z =
      (s-T) • (heat p a V-V) + e • ((heat p a w-w)+l • (heat p a q-q)) := by
    rw [hz]
    simp only [← heatCLM_eq_heat p a ha,map_add,map_smul,smul_sub,smul_add]
    abel
  rw [h₁]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hw ?_)) he.le
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)

lemma slow_trial {F : X} (hst : s ≤ t) (hm : mild p n 1 s (Icc s t) w f u)
    (hc : ContinuousOn f (Icc s t)) (hl : lap p v (V-F))
    (hP : ContinuousOn P (Icc s t)) (hh : ContinuousOn h (Icc s t))
    (h₀ : ‖heat p (t-s) (P s)-P s‖ ≤ D)
    (hd : ∀ x ∈ Ioo s t, ∃ (R : X) (a b c : ℝ),
      HasDerivAt P (V+R) x ∧ HasDerivAt h (a+b+c) x ∧
      ‖heat p (t-x) V-V‖ ≤ a ∧ ‖heat p (t-x) R-R‖ ≤ b ∧ ‖f x-F-R‖ ≤ c) :
    ‖u t-v-P t‖ ≤ ‖u s-v-P s‖ + D + (h t-h s) := by
  refine (transport_estimate hst hm hc hl hP hh ?_).trans
    (add_le_add (add_le_add le_rfl h₀) le_rfl)
  intro x hx
  obtain ⟨R,a,b,c,h₁,h₂,h₃,h₄,h₅⟩ := hd x hx
  exact ⟨_,_,h₁,h₂,heat_force (sub_nonneg.mpr hx.2.le) h₃ h₄ h₅⟩

end FoldExit.Inner
