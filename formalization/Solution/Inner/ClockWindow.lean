module

public import Solution.Inner.MeanOverlap
public import Solution.Inner.ContactDamping

public section

/-! # Localization of the expanding interval on the physical time axis -/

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

lemma Scale.clock (h : Scale e a) (z : Contact) (hs : |s| ≤ length a) :
    |e*fastTime z e s-z.T| ≤ a^60 := by
  rw [fastTime,mul_div_cancel₀ _ h.eps.ne',slowTime,add_sub_cancel_left,abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq h.overlap

lemma Scale.in_window (h : Scale e a) (hs : |s| ≤ length a)
    (ht : fastTime z e s ≤ r.t) : nearby e z r (fastTime z e s) := by
  refine ⟨ht,(h.clock z hs).trans ?_⟩
  rw [h.eta,show Real.sqrt (a^32) = a^16 by
    rw [show a^32=(a^16)^2 by ring,Real.sqrt_sq (pow_nonneg h.pos.le _)],
    ← pow_add]
  exact h.order (by decide)

lemma Scale.width (h : Scale e a) (z : Contact) (hs : |s| ≤ length a)
    (ht : |t| ≤ length a) :
    e*(fastTime z e t-fastTime z e s) ≤ 2*a^60 := by
  linarith only [(abs_le.mp (h.clock z ht)).2,(abs_le.mp (h.clock z hs)).1]

lemma Scale.before_cap (h : Scale e a) (hs : |s| ≤ length a) (ht : z.T ≤ 9*B.b/8)
    (hd : a^60 ≤ B.b/2) (hb : 0 < B.b) : e*fastTime z e s < 2*B.b := by
  linarith only [ht,hd,hb,(abs_le.mp (h.clock z hs)).2]

lemma Late.variation (h : Late S J q₀ n e x z r H A) (hs : nearby e z r s)
    (ht : nearby e z r t) (hst : s ≤ t) :
    ‖r.v t - r.v s‖ ≤ actualRate A B.b * (e*(t-s)) := by
  rw [← mul_assoc,mul_comm (actualRate _ _) e]
  have hh := (h.stopped.mild le_rfl).2.2.1
  refine left_estimate hst (mul_nonneg h.he.1.le (actualRate_pos A h.hb.1).le)
    (hh.mono (Icc_subset_Icc (h.time hs).2.le ht.1)) ?_
  intro y hy
  obtain ⟨V,_,hd,hv⟩ := h.actual (nearby.interval h.he.1 hs ht (Ioo_subset_Icc_self hy))
  refine ⟨_,hd,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.he.1]
  exact mul_le_mul_of_nonneg_left hv h.he.1.le

lemma Late.cap_hit (h : Late S J q₀ n e x z r H A) (ha : Scale e a) (hs : |s| ≤ length a)
    (ht : z.T ≤ 9*B.b/8) (hd : a^60 ≤ B.b/2) (hc : fastTime z e s = r.t) :
    avg (r.u (fastTime z e s)) = B.ρ := by
  have hu := ha.before_cap hs ht hd h.hb.1
  rw [hc] at hu ⊢
  exact h.stopped.term.resolve_right hu.ne

end FoldExit.Inner
