module

public import Solution.Inner.WindowResponse

public section

/-! # Three heat moduli on the growing inner interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp

lemma Scale.heat_orders (h : Scale e a) (hd : d ∈ Icc (0:ℝ) (2*a^60)) :
    d^(3/4:ℝ) ≤ 2*a^45 ∧ Real.sqrt d ≤ 2*a^30 ∧
    Real.sqrt (Real.sqrt d) ≤ 2*a^15 := by
  have hp := h.pos
  have h₁ : Real.sqrt d ≤ 2*a^30 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [hd.2,pow_nonneg hp.le 60]⟩
  refine ⟨?_,h₁,Real.sqrt_le_iff.mpr
    ⟨by positivity,by linarith only [h₁,pow_nonneg hp.le 30]⟩⟩
  refine (Real.rpow_le_rpow hd.1 hd.2 (by norm_num : (0:ℝ) ≤ 3/4)).trans ?_
  rw [Real.mul_rpow (by norm_num) (pow_nonneg hp.le _),← Real.rpow_natCast_mul hp.le,
    show ((60:ℕ):ℝ)*(3/4:ℝ)=(45:ℕ) by norm_num,Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (3/4:ℝ) ≤ 1)) (pow_nonneg hp.le _)

lemma slow_log_heat (hd : d ∈ Ioc (0:ℝ) 1) :
    Real.sqrt d*logWeight d ≤ 4*Real.sqrt (Real.sqrt d) := by
  have hs := Real.sqrt_pos.mpr hd.1
  have hv := Real.sqrt_pos.mpr hs
  have h := sqrt_log_bound hs (Real.sqrt_le_one.mpr hd.2)
  rw [Real.log_sqrt hd.1.le,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  have hu : Real.sqrt (Real.sqrt d)*logWeight d ≤ 4 := by
    unfold logWeight
    linarith only [h,hv]
  have ht := mul_le_mul_of_nonneg_left hu hv.le
  rwa [← mul_assoc,Real.mul_self_sqrt hs.le,mul_comm _ (4:ℝ)] at ht

lemma Scale.heat_star (h : Scale e a) (hd : d ∈ Icc (0:ℝ) (2*a^60)) (hd' : d ≤ 1)
    (hw : 0 < d → ‖heat p d w-w‖ ≤ C*Real.sqrt d * logWeight d) :
    ‖heat p d w-w‖ ≤ (8*|C|)*a^15 := by
  rcases hd.1.eq_or_lt with hl|hl
  · have := h.pos
    rw [← hl,heat_zero,sub_self,norm_zero]
    positivity
  refine (hw hl).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul (le_abs_self _) ((slow_log_heat ⟨hl,hd'⟩).trans
    (mul_le_mul_of_nonneg_left (h.heat_orders hd).2.2 (by norm_num)))
      (mul_nonneg (Real.sqrt_nonneg _) (logWeight_pos _).le) (abs_nonneg _)).trans_eq (by ring)

end FoldExit.Inner
