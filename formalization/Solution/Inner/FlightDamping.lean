module

public import Solution.Inner.FlightDuration

public section

/-! # Polynomial majorant for the exponentially damped tail -/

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
variable {R σ L U P : ℝ} {ψ : X}
variable {T : ℝ}
variable {N : ℝ} {q : ScalarData} {g : Chart}
open MeasureTheory FoldExit.Outgoing
variable {k c l : ℝ} {f : ℝ → ℝ} {G₀ : ℝ → X}
variable {o : ℝ → ℝ} {Q : ℝ}

lemma duration_decay {c : ℝ} (hc : 0 < c) (hn : 0 < N) (ha : 0 < a)
    (ht : (16*a^16)⁻¹ ≤ 4*N*(t-s)) :
    Real.exp (c*(s-t)) ≤ (64*N/c)*a^16 := by
  have hf : c ≤ 64*N*a^16*(c*(t-s)) := by
    have hv := mul_le_mul_of_nonneg_left ht (show 0 ≤ c*(16*a^16) by positivity)
    rw [mul_assoc c _ _,mul_inv_cancel₀ (by positivity : 16*a^16 ≠ 0),mul_one] at hv
    linarith only [hv]
  rw [show c*(s-t)= -(c*(t-s)) by ring,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  apply le_of_mul_le_mul_left _ hc
  rw [mul_one,← mul_assoc,← mul_assoc, mul_div_cancel₀ _ hc.ne']
  exact hf.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity))

lemma Flight.damping (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (ha : 16*a^16 ≤ B.ρ/2) :
    Real.exp (μ p 1/2*(flightStart ip n z w e a-r.t)) ≤ (64*N/(μ p 1/2))*a^16 :=
  duration_decay (half_pos (mu_pos ip.rp.fc.fb.hL one_pos)) (zero_lt_one.trans_le h.rates.one)
    h.powers.pos (h.duration hP ha)

end FoldExit.Inner
