module

public import Solution.Inner.HeatOrders

@[expose] public section

/-! # Uniform heat bounds along the Airy trial and its derivative -/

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

structure HeatBounds (p : Model) (z : Contact) (ψ w : X) (a L : ℝ) : Prop where
  pos : 0 ≤ L
  field : ∀ d ∈ Icc (0:ℝ) (2*a^60), ‖heat p d z.V-z.V‖ ≤ L*a^45
  slope : ∀ d ∈ Icc (0:ℝ) (2*a^60), ‖heat p d ψ-ψ‖ ≤ L*a^30
  star : ∀ d ∈ Icc (0:ℝ) (2*a^60), ‖heat p d w-w‖ ≤ L*a^15

lemma Window.heat_bounds (h : Window S J q₀ n e x z r H A a M)
    (hd : 2*a^60 ≤ B.b/2)
    (hw : ∀ d ∈ Ioc (0:ℝ) (B.b/2), ‖heat p d w-w‖ ≤ C*Real.sqrt d*logWeight d)
    (h₁ : 2*|3*reducedCost A J B.b M| ≤ K) (h₂ : 2*psiSize A M ≤ K) (h₃ : 8*|C| ≤ K) :
    HeatBounds p z (psi p n (buildChart ip.rp.fc n) z) w a K := by
  have hp := h.powers.pos
  have hk : 0 ≤ K := (show 0 ≤ 8*|C| by positivity).trans h₃
  refine ⟨hk,?_,?_,?_⟩
  · intro d ht
    have hv := field_heat h.toEntry A h.uniform h.chart ⟨ht.1,ht.2.trans hd⟩
    have hd' := (h.powers.heat_orders ht).1
    refine hv.trans ((mul_le_mul (le_abs_self _) hd'
      (Real.rpow_nonneg ht.1 _) (abs_nonneg _)).trans ?_)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hp.le 45))
  · intro d ht
    have hv := psi_heat h.toEntry A h.uniform h.chart ht.1
    refine hv.trans ((mul_le_mul_of_nonneg_right (h.powers.heat_orders ht).2.1
      (show 0 ≤ psiSize A M from Real.sqrt_nonneg _)).trans ?_)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hp.le 30))
  intro d ht
  have ht' := ht.2.trans hd
  have hb : B.b/2 ≤ 1 := by linarith only [h.red.lo,h.toEntry.time]
  exact (h.powers.heat_star ht (ht'.trans hb) (fun h₀ => hw d ⟨h₀,ht'⟩)).trans
    (mul_le_mul_of_nonneg_right h₃ (pow_nonneg hp.le _))

end FoldExit.Inner
