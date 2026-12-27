module

public import Solution.Inner.CompactMean

public section

/-! # Bounds for the sum norm in the exit expansion -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Estimate
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {D : Box} {n k j d : ℕ} {m : Family} {x y : Input}
    {u v w : Exit} {α β s t c C e E r K L M : ℝ} {a b : Terms} {A : Airy} {F : ℕ → Input → Exit}

lemma nonneg (u : Exit) : 0 ≤ size u :=
  add_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _)

lemma time (u : Exit) : |u.1| ≤ size u :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))

lemma norm_le (u : Exit) : ‖u‖ ≤ size u := by
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs]
  exact max_le (time _) (max_le
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (norm_nonneg _))))

lemma le_norm (u : Exit) : size u ≤ 3*‖u‖ := by
  have h₁ : |u.1| ≤ ‖u‖ := le_max_left _ _
  have h₂ : ‖u.2.1‖ ≤ ‖u‖ := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : ‖u.2.2‖ ≤ ‖u‖ := (le_max_right _ _).trans (le_max_right _ _)
  unfold size
  linarith only [h₁,h₂,h₃]

lemma triangle (u v : Exit) : size (u+v) ≤ size u+size v := by
  simp only [size,Prod.fst_add,Prod.snd_add]
  linarith only [abs_add_le u.1 v.1,norm_add_le u.2.1 v.2.1,norm_add_le u.2.2 v.2.2]

lemma smul (t : ℝ) (u : Exit) : size (t • u) = |t| * size u := by
  simp only [size,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,norm_smul,Real.norm_eq_abs,mul_add]

lemma neg (u : Exit) : size (-u) = size u := by simp [size]

lemma sub_triangle (u v : Exit) : size (u-v) ≤ size u+size v := by
  simpa only [sub_eq_add_neg,neg] using triangle u (-v)

lemma dist_triangle (u v w : Exit) : size (u-w) ≤ size (u-v)+size (v-w) := by
  simpa only [sub_add_sub_cancel] using triangle (u-v) (v-w)

lemma smul_le (h : 0 ≤ t) (ht : t ≤ s) (u : Exit) : size (t • u) ≤ s*size u := by
  rw [smul,abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_right ht (nonneg _)

end FoldExit.Estimate
