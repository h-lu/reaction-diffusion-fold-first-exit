module

public import Solution.ArcTest.Barriers

@[expose] public section

/-! # A uniform sign for the derivative of the cosine quotient -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.ArcTest

set_option autoImplicit false

variable {f g u v y z A V H D M P F G : ℝ → ℝ}
  {s t x a b c d k l r ε δ α β σ η : ℝ}

open Real

lemma sin_pos (hx : x ∈ Ioc 0 stop) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt (half_lt_self pi_pos))

lemma cos_range (hx : x ∈ Icc 0 stop) : cos x ∈ Icc (0:ℝ) 1 :=
  ⟨cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr stop_pos.le).trans hx.1,hx.2⟩,cos_le_one _⟩

def close (A : ℝ → ℝ) :=
  ∀ x ∈ Ioc 0 stop, |A x - cos x| ≤ 1/128 ∧ ∃ a : ℝ, HasDerivAt A a x ∧ |a + sin x| ≤ 1/128

lemma numerator (ha : |a - cos x| ≤ 1/128) (hb : |b + sin x| ≤ 1/128) :
    7/8 ≤ a*cos x-b*sin x ∧ a*sin x ≤ 2 := by
  have he : |(a-cos x)*cos x| ≤ 1/128 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ha
  have hd : |(b+sin x)*sin x| ≤ 1/128 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hb
  refine ⟨by linarith only [abs_le.mp he |>.1,abs_le.mp hd |>.2,sin_sq_add_cos_sq x],?_⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans ?_
  have ht := abs_add_le (a-cos x) (cos x)
  rw [sub_add_cancel] at ht
  linarith only [ht,ha,abs_cos_le_one x]

def quotient (A : ℝ → ℝ) (x : ℝ) := A x / sin x

lemma exceeds (hx : x ∈ Ioc 0 stop) (hd : 1 - cos x ≤ d) :
    1/2 ≤ d / sin x ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos (sin_pos hx))]
  linarith only [hd,sin_sq_add_cos_sq x,sq_nonneg (1-cos x)]

lemma close.bounds (hc : close A) (hx : x ∈ Ioc 0 stop) (hd : 1 - cos x ≤ d) :
    ∃ a, HasDerivAt (quotient A) a x ∧ 1/8 ≤ -(a*d) ∧ 1/8 ≤ -(a*d) - quotient A x*d/4 := by
  have hp := sin_pos hx
  obtain ⟨ha,b,hb,he⟩ := hc x hx
  obtain ⟨h₁,h₂⟩ := numerator ha he
  refine ⟨_,hb.div (hasDerivAt_sin _) hp.ne',?_⟩
  have hk : 1/4 ≤ A x*cos x - b*sin x - A x*sin x/4 := by linarith only [h₁,h₂]
  have h₃ := exceeds hx hd
  have h₄ : 1/4 ≤ A x*cos x - b*sin x := by linarith only [h₁]
  constructor
  · refine (show (1:ℝ)/8 = 1/4*(1/2) by norm_num).trans_le
      ((mul_le_mul h₄ h₃ (by norm_num) (by linarith only [h₄])).trans_eq ?_)
    ring
  refine (show (1:ℝ)/8 = 1/4*(1/2) by norm_num).trans_le
    ((mul_le_mul hk h₃ (by norm_num) (by linarith only [hk])).trans_eq ?_)
  unfold quotient
  field_simp
  ring

end FoldExit.ArcTest
