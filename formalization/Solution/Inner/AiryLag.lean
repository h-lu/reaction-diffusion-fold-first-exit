module

public import Solution.Inner.LagPowers

public section

/-! # Cancellation of the singular lag at the entrance to the inner clock -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {E M : ℝ}
    {e a d L K : ℝ} {z : Contact} {x : Input} {y P : ℝ → X} {pStar : X} {n : ℕ}

lemma Scale.airy_cost (h : Scale e a) {k ν₀ : ℝ}
    (hk : 1/4 ≤ k) (hn : 3/8 ≤ ν₀) :
    |η e*wFun k ν₀ (-length a) + Real.sqrt (ν₀/k)*Real.sqrt (a^60) +
       e/(4*k*a^60)| ≤ 3*a^42 := by
  have hp := h.pos
  have hk' : 0 < k := by linarith only [hk]
  have hn' : 0 < ν₀ := by linarith only [hn]
  obtain ⟨hl,hu⟩ := wFun_neg_bounds hk' hn' h.long
  have hb := beta_power hk hn
  have hz : 2 ≤ 32*k*betaOf k ν₀ ^ (3/2:ℝ) := by nlinarith only [hk,hb]
  have hm : length a ^ (5/2:ℝ) = (a^10)⁻¹ := by
    rw [length,Real.inv_rpow (pow_nonneg hp.le _),← Real.rpow_natCast_mul hp.le,
      show ((4:ℕ):ℝ)*(5/2:ℝ) = (10:ℕ) by norm_num,Real.rpow_natCast]
  have hx : 5/(32*k*betaOf k ν₀^(3/2:ℝ)*length a^(5/2:ℝ)) ≤ 3*a^10 := by
    have hc := (by norm_num : (0:ℝ)<2).trans_le hz
    rw [hm,div_le_iff₀ (by positivity),mul_comm _ (a^10)⁻¹,← mul_assoc,
      mul_assoc 3 (a^10),mul_inv_cancel₀ (pow_pos hp 10).ne',mul_one]
    linarith only [hz]
  have he : Real.sqrt (a^60) = η e*Real.sqrt (length a) := by
    rw [← h.overlap,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (eta_positive h.eps).le]
  rw [he,h.leading_term hk',mul_left_comm (Real.sqrt (ν₀/k)),← mul_add,← mul_add,
    abs_mul,abs_of_pos (eta_positive h.eps),abs_of_nonneg hl]
  exact (mul_le_mul_of_nonneg_left (hu.trans hx) (eta_positive h.eps).le).trans_eq
    (by rw [h.eta]; ring)

lemma Scale.mean_cost (h : Scale e a) {k ν₀ A α v w x y R : ℝ}
    (hk : 1/4 ≤ k) (hn : 3/8 ≤ ν₀)
    (ha : |x-y+e/(4*k*a^60)| ≤ A*a^42)
    (hb : |y-v| ≤ L*a^42)
    (hc : |v-α+Real.sqrt (ν₀/k)*Real.sqrt (a^60)| ≤ R*a^42)
    (hw : w = wFun k ν₀ (-length a)) :
    |(x-α)/η e-w| ≤ (A+L+R+3)*a^10 := by
  have hp := eta_positive h.eps
  have hd := h.airy_cost hk hn
  rw [hw,div_sub' hp.ne']
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hm : (A+L+R+3)*a^10 * η e = (A+L+R+3)*a^42 := by rw [h.eta]; ring
  rw [hm]
  rw [abs_le] at ha hb hc hd ⊢
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2]

end FoldExit.Inner
