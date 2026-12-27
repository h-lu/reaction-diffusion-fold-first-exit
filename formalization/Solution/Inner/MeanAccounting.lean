module

public import Solution.Inner.ScaledTaylor

public section

/-! # Separate the retained drift from the cubic, mixed and field errors -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {x y R B N D P T F A h v w J : ℝ}

lemma mean_identity (q : ScalarData) (he : 0 < e)
    (hd : D = (F+e*T)/η e^2) :
    ((D-q.k*x^2-q.ν*s)/η e - q.rhs e s) * e =
    (F-q.k*(η e*x)^2-q.c*(η e*x)^3-A-η e*x*B) +
    (η e*x*(B-(η e^2*s)*q.m)) +
    (A-(η e^2*s)*q.ν-e*(q.b+q.logTerm e s*q.d)) +
    e*(q.c*(x^3-q.W s^3)) + e*(s*(x-q.W s)*q.m) + e*(T-q.χ) := by
  have hp := eta_positive he
  have hr : q.rhs e s = q.c*q.W s^3+s*q.W s*q.m+(q.b+q.logTerm e s*q.d)+q.χ := rfl
  rw [hr,hd,div_eq_mul_inv,div_eq_mul_inv]
  generalize q.logTerm e s = l
  have ht := eta_cube he
  generalize η e = t at hp ht ⊢
  rw [← ht]
  field_simp
  ring

lemma account_mean (q : ScalarData) (h : q.bounded K) (he : 0 < e)
    (hd : D = (F+e*T)/η e^2)
    (h₁ : |F-q.k*(η e*x)^2-q.c*(η e*x)^3-A-η e*x*B| ≤
      e*(K*(a^32*x^4+a^28*x^2+a^24)))
    (h₂ : |η e*x*(B-(η e^2*s)*q.m)| ≤ e*(K*(a^22*|x|)))
    (h₃ : |A-(η e^2*s)*q.ν-e*(q.b+q.logTerm e s*q.d)| ≤ e*(K*v))
    (h₄ : |T-q.χ| ≤ K*y) :
    |(D-q.k*x^2-q.ν*s)/η e-q.rhs e s| ≤ K*meanRemainder q a s x v y := by
  have h₅ : |q.c*(x^3-q.W s^3)| ≤ K*|x^3-q.W s^3| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h.cubic (abs_nonneg _)
  have h₆ : |s*(x-q.W s)*q.m| ≤ K*(|s| * |x-q.W s|) := by
    rw [abs_mul,abs_mul,mul_comm K]
    exact mul_le_mul_of_nonneg_left h.mixed (by positivity)
  apply le_of_mul_le_mul_right _ he
  rw [show |(D-q.k*x^2-q.ν*s)/η e-q.rhs e s| * e =
      |((D-q.k*x^2-q.ν*s)/η e-q.rhs e s)*e| by rw [abs_mul,abs_of_pos he],
    mean_identity (B := B) (A := A) q he hd]
  have sm {l j : ℝ} (hb : |l| ≤ j) : |e*l| ≤ e*j := by
    rw [abs_mul,abs_of_pos he]
    exact mul_le_mul_of_nonneg_left hb he.le
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃))
        (sm h₅))) (sm h₆))) (sm h₄)).trans_eq ?_)
  unfold meanRemainder
  ring

end FoldExit.Inner
