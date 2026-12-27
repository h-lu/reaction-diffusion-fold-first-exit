module

public import Solution.Estimate.ReducedBound

public section

/-! # Interpolation of the two error scales in the finite-index case -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Estimate
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {D : Box} {n k j d : ℕ} {m : Family} {x y : Input}
    {u v w : Exit} {α β s t c C e E r K L M : ℝ} {a b : Terms} {A : Airy} {F : ℕ → Input → Exit}

lemma third_weight (hh : 1 ≤ p.h) (hd : d < 3) (n : ℕ) :
    1/q p n^p.h ≤ rate p n d^(1/16:ℝ) := by
  have hq := q_pos p n
  unfold rate
  rw [one_div,one_div,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul hq.le,
    ← Real.rpow_natCast (q p n) p.h]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  apply Real.rpow_le_rpow_of_exponent_le (q_ge_one p n)
  have h : p.h+d+1 ≤ p.h*16 := by omega
  have h' : ((p.h+d+1:ℕ):ℝ) ≤ p.h*16 := by exact_mod_cast h
  linarith only [h']

lemma joint_factor (hs : 0 < s) (hr : 0 ≤ r) (hr' : r ≤ s) (ht : t ≤ s^(1/16:ℝ)) :
    r*t ≤ s^(17/16:ℝ) := by
  calc
    r*t ≤ s*s^(1/16:ℝ) := (mul_le_mul_of_nonneg_left ht hr).trans
      (mul_le_mul_of_nonneg_right hr' (by positivity))
    _ = _ := by rw [show (17/16:ℝ)=1+1/16 by norm_num,Real.rpow_add hs,Real.rpow_one]

lemma joint_weights (hh : 1 ≤ p.h) (hd : d < 3) (n : ℕ) (he : e ∈ Ioc (0:ℝ) 1) :
    let r := rate p n d
    η e^2*r + e/q p n^p.h + e^(17/16:ℝ) ≤ 3*(r+e)^(17/16:ℝ) := by
  intro r
  have hr : 0 < r := rate_pos p n d
  have hp := add_pos hr he.1
  have h₀ : r ≤ r+e := le_add_of_nonneg_right he.1.le
  have h₁ : e ≤ r+e := le_add_of_nonneg_left hr.le
  have h₂ : η e^2 ≤ (r+e)^(1/16:ℝ) := by
    rw [eta_sq he.1]
    exact (Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num : (1/16:ℝ) ≤ 2/3)).trans
      (Real.rpow_le_rpow he.1.le h₁ (by norm_num))
  have h₃ := (third_weight hh hd n).trans (Real.rpow_le_rpow hr.le h₀ (by norm_num))
  have h₄ := joint_factor hp hr.le h₀ h₂
  have h₅ := joint_factor hp he.1.le h₁ h₃
  have h₆ := Real.rpow_le_rpow he.1.le h₁ (by norm_num : (0:ℝ) ≤ 17/16)
  rw [mul_one_div] at h₅
  linarith only [h₄,h₅,h₆]

end FoldExit.Estimate
