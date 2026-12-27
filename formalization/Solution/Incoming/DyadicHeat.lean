module

public import Solution.Incoming.VelocityStep

@[expose] public section

/-! # A dyadic estimate for heat increments on a shrinking time interval -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {s t T y B M d : ℝ} {q : X} {V : ℝ → X}

lemma half_heat (p : Model) (hd : 0 ≤ d) (u : X) :
    ‖heat p d (heat p d u) - heat p d u‖ ≤ (1/2)*‖heat p (2*d) u - u‖ := by
  rw [← Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),← norm_smul]
  refine lp.norm_mono (by norm_num) fun j => ?_
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    heat_apply p _ hd,heat_apply p _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd)]
  rw [show -μ p j*(2*d) = -μ p j*d + -μ p j*d by ring,Real.exp_add]
  let r := Real.exp (-μ p j*d)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mu_nonneg p _)) hd)
  change ‖r*(r*u j)-r*u j‖ ≤ ‖(1/2:ℝ)*(r*r*u j-u j)‖
  rw [← mul_assoc r,← sub_mul,← sub_one_mul (r*r) (u j),← mul_assoc (1/2:ℝ),Real.norm_eq_abs,
    Real.norm_eq_abs,abs_mul,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hr₂ := mul_le_of_le_one_right hr.le hr'
  rw [abs_of_nonpos (sub_nonpos.mpr hr₂),abs_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (hr₂.trans hr')))]
  linarith only [sq_nonneg (1-r)]

lemma dyadic_heat (p : Model) (hd : 0 ≤ d) (u v : X) :
    ‖heat p d u-u‖ ≤ 2*‖u-heat p d v‖ + (1/2)*‖heat p (2*d) v-v‖ := by
  have h := (norm_sub_le_norm_sub_add_norm_sub (heat p d u) (heat p d (heat p d v)) u).trans
    (add_le_add (heat_difference p hd _ _)
      ((norm_sub_le_norm_sub_add_norm_sub _ (heat p d v) _).trans
        (add_le_add (half_heat p hd v) (norm_sub_rev _ _).le)))
  exact h.trans_eq (by ring)

def dyadicGap := 1 - (1/2:ℝ) * 2^(3/4:ℝ)

lemma dyadicGap_pos : 0 < dyadicGap := by
  have h : (2:ℝ)^(3/4:ℝ) < 2 := by
    simpa using (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
      (by norm_num : (3/4:ℝ) < 1))
  unfold dyadicGap
  linarith only [h]

lemma dyadic_induction {f : ℝ → ℝ} {A L τ : ℝ}
    (hd : d ∈ Ioc (0:ℝ) τ) (hτ : τ ≤ 1) (hA : 0 ≤ A) (hL : L ≤ dyadicGap*A)
    (step : ∀ x ∈ Icc d τ, f x ≤ A*x^(3/4:ℝ) ∨
      (2*x ≤ τ ∧ f x ≤ L*x + 1/2*f (2*x))) :
    f d ≤ A*d^(3/4:ℝ) := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/d) (by norm_num : (1:ℝ) < 2)
  suffices h : ∀ k : ℕ, ∀ x ∈ Icc d τ, 1 < (2:ℝ)^k*x → f x ≤ A*x^(3/4:ℝ) from
    h N d (left_mem_Icc.mpr hd.2) ((div_lt_iff₀ hd.1).mp hN)
  intro k
  induction k with
  | zero =>
    intro x hx h
    rw [pow_zero,one_mul] at h
    exact (h.not_ge (hx.2.trans hτ)).elim
  | succ k ih =>
    intro x hx h
    rcases step x hx with h₁|⟨hm,h₁⟩
    · exact h₁
    have hp := hd.1.trans_le hx.1
    rw [pow_succ,mul_assoc] at h
    have hi := ih (2*x) ⟨by linarith only [hx.1,hp],hm⟩ h
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le] at hi
    have hs : x ≤ x^(3/4:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hp (hx.2.trans hτ) (by norm_num : (3/4:ℝ) ≤ 1)
    have hl := mul_le_mul hL hs hp.le (mul_nonneg dyadicGap_pos.le hA)
    unfold dyadicGap at hl
    linarith only [hl,h₁,hi]

end FoldExit.Incoming
