module

public import Solution.Analytic.SeriesNorm

@[expose] public section

/-! # Uniform quadratic control of the analytic reaction -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
variable {p : Model} {n k j l : ℕ} {r t s a b c R M A C L K : ℝ} {u v w y : X}
variable {P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ}

def Quadratic (p : Model) (a C : ℝ) :=
  ∀ r ≥ (0:ℝ), ∀ t ≥ (0:ℝ), ∀ A ≤ a, ∀ u v : X, ‖boost r t u‖ ≤ A → ‖boost r t v‖ ≤ A →
    ‖boost r t (rawNonlin p u v)‖ ≤ C*A^2

theorem analytic_reaction (ha : admissible p) (hx : analyticZero p) :
    ∃ a > (0:ℝ), ∃ C > (0:ℝ), Quadratic p a C := by
  obtain ⟨P,R,S⟩ := slice_series ha hx
  let D := 2*Dual.cost p 0
  let L := 1+embedding p+D
  let M := ∑' n : ℕ, ‖P (n+2)‖*R^n
  have h₀ := embedding_nn p
  have h₁ := Dual.cost_pos p 0
  have hD : 0 < D := by unfold D; positivity
  have hL : 0 < L := by unfold L; positivity
  have hR := S.pos
  have hM : 0 ≤ M := tsum_nonneg fun _ => by positivity
  refine ⟨R/2/L,by positivity,1+M*D^2,by positivity,?_⟩
  intro r hr t ht A ha' u v hu hv
  have hA := (norm_nonneg _).trans hu
  have hb : L*A < R := ((le_div_iff₀' hL).mp ha').trans_lt (half_lt_self hR)
  have he := (mul_le_mul_of_nonneg_right (show embedding p ≤ L by
    unfold L; linarith only [hD]) hA).trans_lt hb
  have hd := (mul_le_mul_of_nonneg_right (show D ≤ L by
    unfold L; linarith only [h₀]) hA).trans hb.le
  refine (S.bound ha.1 hr ht hu hv he (by rw [← mul_assoc]; exact hd)).trans ?_
  rw [← mul_assoc 2,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

end FoldExit.Analytic
