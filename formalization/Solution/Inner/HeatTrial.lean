module

public import Solution.Inner.HeatWindow

public section

/-! # Apply the heat bounds to both terms in the trial curve -/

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

lemma HeatBounds.trial (h : HeatBounds p z v w a K) (u : Scale e a)
    (hd : d ∈ Icc (0:ℝ) (2*a^60)) (hs : |s-z.T| ≤ a^60)
    (hl : |b| ≤ (a^10)⁻¹) :
    let f := (s-z.T) • z.V + e • (w+b • v)
    ‖heat p d f-f‖ ≤ e*(3*K*a^9) := by
  intro f
  have ha := u.pos
  have hk := h.pos
  have hh := heat_trial (z := f) hd.1 (h.field d hd) (h.star d hd) (h.slope d hd)
    u.eps (s := s) (l := b) (T := z.T) rfl
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_right hs (show 0 ≤ K*a^45 by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (K*a^15)) (mul_le_mul_of_nonneg_right hl
      (show 0 ≤ K*a^30 by positivity))) u.eps.le)).trans ?_)
  rw [show (a^10)⁻¹*(K*a^30) = K*a^20 by field_simp,show a^60*(K*a^45) = e*(K*a^9)
    by rw [u.parameter]; ring]
  linarith only [mul_le_mul_of_nonneg_left (u.order (by decide : 9 ≤ 15)) (mul_nonneg u.eps.le hk),
    mul_le_mul_of_nonneg_left (u.order (by decide : 9 ≤ 20)) (mul_nonneg u.eps.le hk)]

lemma HeatBounds.rate (h : HeatBounds p z v w a K) (u : Scale e a)
    (hd : d ∈ Icc (0:ℝ) (2*a^60)) (hs : |s| ≤ (a^17)⁻¹) :
    ‖heat p d ((η e*s) • v)-(η e*s) • v‖ ≤ K*a^45 := by
  have ha := u.pos
  have hk := h.pos
  rw [← heatCLM_eq_heat p _ hd.1,map_smul,heatCLM_eq_heat,← smul_sub,
    norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (eta_positive u.eps),u.eta]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hs (pow_nonneg ha.le _))
    (h.slope d hd) (norm_nonneg _) (by positivity)).trans_eq (by field_simp)

end FoldExit.Inner
