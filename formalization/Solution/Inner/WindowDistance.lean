module

public import Solution.Inner.WindowMean

@[expose] public section

/-! # Distances to contact while the scaled mean stays confined -/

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

def frameSize {b : ℝ} (S : StripData ip D b) (J : LagRates) (ρ M : ℝ)
    (H : SpatialWindow ip) (A : OperatorWindow ip) :=
  max 1 (max (slowSize S J ρ M A) (lapFactor S J ρ M H A))

lemma Scale.inv_order (h : Scale e a) (n : ℕ) : 1 ≤ (a^n)⁻¹ :=
  (one_le_inv₀ (pow_pos h.pos _)).mpr (pow_le_one₀ h.pos.le h.unit)

lemma Window.frame_size (h : Window S J q₀ n e x z r H A a M) :
    let d := frameSize S J B.ρ M H A * a^15
    e ≤ d ∧ lapFactor S J B.ρ M H A * Real.sqrt (η e) ≤ d := by
  intro d
  let L := frameSize S J B.ρ M H A
  have h₁ : 1 ≤ L := le_max_left _ _
  have h₂ : lapFactor S J B.ρ M H A ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hp := h.powers
  constructor
  · rw [hp.parameter]
    exact (hp.order (by decide : 15 ≤ 96)).trans
      (le_mul_of_one_le_left (pow_nonneg hp.pos.le _) h₁)
  rw [hp.eta,show a^32=(a^16)^2 by ring,Real.sqrt_sq (pow_nonneg hp.pos.le _)]
  exact mul_le_mul h₂ (hp.order (by decide : 15 ≤ 16))
    (pow_nonneg hp.pos.le _) (zero_le_one.trans h₁)

lemma Window.distance (h : Window S J q₀ n e x z r H A a M) (hs : allowed z r e a s)
    (hu : |scaledMean (buildChart ip.rp.fc n) z r e s| ≤ (a^17)⁻¹) :
    let t := fastTime z e s
    ‖(avg (r.u t),r.v t)-(critical (buildChart ip.rp.fc n) z,z.v)‖ ≤
      frameSize S J B.ρ M H A*a^15 := by
  intro t
  have hp := h.powers
  have ha := hp.pos
  let L := frameSize S J B.ρ M H A
  have h₁ : 1 ≤ L := le_max_left _ _
  have h₂ : slowSize S J B.ρ M A ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  refine max_le ?_ ((h.slow_bound hs).trans (mul_le_mul h₂
    (hp.order (by decide : 15 ≤ 60)) (pow_nonneg ha.le _) (zero_le_one.trans h₁)))
  rw [scaledMean,abs_div,abs_of_pos (eta_positive h.he.1),div_le_iff₀ (eta_positive h.he.1),
    hp.eta] at hu
  rw [show (a^17)⁻¹*a^32 = a^15 by field_simp] at hu
  exact hu.trans (le_mul_of_one_le_left (pow_nonneg ha.le _) h₁)

end FoldExit.Inner
