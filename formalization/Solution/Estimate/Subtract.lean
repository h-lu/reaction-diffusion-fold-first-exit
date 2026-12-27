module

public import Solution.Estimate.JointWeights

public section

/-! # Subtracting the common leading part of two actual exits -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Estimate
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {D : Box} {n k j d : ℕ} {m : Family} {x y : Input}
    {u v w : Exit} {α β s t c C e E r K L M : ℝ} {a b : Terms} {A : Airy} {F : ℕ → Input → Exit}

lemma leading_nonneg (a b : Terms) : 0 ≤ leading a b :=
  add_nonneg (add_nonneg (nonneg _) (nonneg _)) (nonneg _)

lemma correction_bound (a b : Terms) (he : e ∈ Ioc (0:ℝ) 1) :
    size ((a.approx e-b.approx e)-(a.E0-b.E0)) ≤ η e^2*leading a b+e*size (a.E3-b.E3) := by
  have hi : (a.approx e-b.approx e)-(a.E0-b.E0) =
      (η e^2 • (a.E2-b.E2)+(e*ell e) • (a.Elog-b.Elog))+e • (a.E3-b.E3) := by
    simp only [Terms.approx,smul_sub]
    abel
  rw [hi]
  refine (triangle _ _).trans (add_le_add ?_ (smul_le he.1.le le_rfl _))
  refine (triangle _ _).trans ((add_le_add (smul_le (sq_nonneg _) le_rfl _)
    (smul_le (log_nonneg he) (Inner.eps_log he.1) _)).trans ?_)
  rw [leading,mul_add,mul_add]
  exact add_le_add_left (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (nonneg _))) _

lemma combined (he : e ∈ Ioc (0:ℝ) 1)
    (hu : size (u-a.approx e) ≤ C*e^(17/16:ℝ))
    (hv : size (v-b.approx e) ≤ C*e^(17/16:ℝ)) :
    size ((u-v)-(a.E0-b.E0)) ≤ η e^2*leading a b+e*size (a.E3-b.E3)+2*C*e^(17/16:ℝ) := by
  rw [show u-v-(a.E0-b.E0) = ((a.approx e-b.approx e)-(a.E0-b.E0))+
    ((u-a.approx e)-(v-b.approx e)) by abel]
  exact (triangle _ _).trans (add_le_add (correction_bound a b he)
    ((sub_triangle _ _).trans ((add_le_add hu hv).trans_eq (by ring))))

lemma finite_error (he : e ∈ Ioc (0:ℝ) 1)
    (hu : size (u-a.approx e) ≤ C*e^(17/16:ℝ))
    (hv : size (v-b.approx e) ≤ C*e^(17/16:ℝ))
    (h₀ : leading a b ≤ L*rate p n d) (h₃ : size (a.E3-b.E3) ≤ K/q p n^p.h)
    (hl : L ≤ M) (hk : K ≤ M) (hc : 2*C ≤ M) :
    size ((u-v)-(a.E0-b.E0)) ≤ M*(η e^2*rate p n d+e/q p n^p.h+e^(17/16:ℝ)) := by
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_right hl (rate_pos _ _ _).le)
  have h₂ := h₃.trans (div_le_div_of_nonneg_right hk (pow_pos (q_pos _ _) _).le)
  refine (combined he hu hv).trans ((add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)) (mul_le_mul_of_nonneg_left h₂ he.1.le))
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg he.1.le (17/16)))).trans_eq ?_)
  ring

end FoldExit.Estimate
