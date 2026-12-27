module

public import Solution.Inner.ComparisonFamily

public section

/-! # Elementary power and exponential estimates for growing intervals -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

lemma small_power (C : ℝ) {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), C*unitOf e^n < d := by
  have ht : Tendsto (fun e => C*unitOf e^n) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow hn.ne',mul_zero] using (unit_tendsto.pow n).const_mul C
  exact ht.eventually_lt_const hd

lemma Scale.inv_le (h : Scale e a) {i j : ℕ} (hle : i ≤ j) :
    (a^i)⁻¹ ≤ (a^j)⁻¹ := by
  simpa only [one_div] using one_div_le_one_div_of_le (pow_pos h.pos j) (h.order hle)

lemma Scale.log (h : Scale e a) : |ell e| ≤ 32*a⁻¹ := by
  have hp := h.pos
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  rw [ell,h.eta,one_div,Real.log_inv,Real.log_pow,abs_neg,abs_mul,abs_of_nonpos
    (Real.log_nonpos hp.le h.unit)]
  norm_num
  linarith only [hl]

lemma Scale.exp_decay (h : Scale e a) (hst : length a/4 ≤ t-s) :
    Real.exp (-1*(t-s)) ≤ 16^4*a^16 := by
  have ha := h.pos
  have ht := Real.add_one_le_exp ((t-s)/4)
  have hv : (a^4)⁻¹/16 ≤ Real.exp ((t-s)/4) := by
    unfold length at hst
    linarith only [ht,hst]
  have hw := pow_le_pow_left₀ (by positivity) hv 4
  rw [← Real.exp_nat_mul,show (↑(4:ℕ):ℝ)*((t-s)/4)=t-s by push_cast; ring] at hw
  rw [neg_one_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact le_trans (le_of_eq (by field_simp))
    (mul_le_mul_of_nonneg_left hw (show 0 ≤ 16^4*a^16 by positivity))

end FoldExit.Inner
