module

public import Solution.Inner.FieldRate

@[expose] public section

/-! # Heat comparison for the forcing during the final flight -/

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

def flightHeatCost (H : SpatialWindow ip) (A : OperatorWindow ip) (b M Y d : ℝ) :=
  Y+2*reducedHeat H M+2*actualHeat H A b+d

lemma Flight.heat_force (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hz : HeatBounds p z (psi p n (buildChart ip.rp.fc n) z) w a Y)
    (ht : t ∈ Icc (flightStart ip n z w e a) r.t) (hd : d ∈ Icc (0:ℝ) (2*a^60)) :
    let g := buildChart ip.rp.fc n
    let l := fieldRateCost ip K (flightCost S J B.ρ M A U) (freezeCost S J B.ρ M U A)
    ‖heat p d (z.V-slow p n g z.v+G p n e (r.u t) (r.v t))-
      (z.V+fieldRate p n g z r t)‖ ≤ flightHeatCost H A B.b M Y l*a^28 := by
  intro g l
  have hn := (h.physical_data (h.segment ht).1).1
  have hf := actual_heat h.toEntry H A h.velocity h.spatial h.early (h.toLate.time hn).1 hn.1 d hd.1
  have hr := reduced_heat h.toEntry H h.uniform h.chart
    (right_mem_Icc.mpr (show B.b/4 ≤ z.T by linarith only [h.red.lo,h.hb.1])) d hd.1
  have ha := h.powers.pos
  have h₀ := (h.powers.heat_orders hd).2.1.trans
    (mul_le_mul_of_nonneg_left (h.powers.order (by decide : 28 ≤ 30)) (by norm_num))
  have h₁ := (hz.field _ hd).trans
    (mul_le_mul_of_nonneg_left (h.powers.order (by decide : 28 ≤ 45)) hz.pos)
  have h₂ := hr.trans (mul_le_mul_of_nonneg_right h₀ (reducedHeat_pos H M).le)
  have h₃ := hf.trans (mul_le_mul_of_nonneg_right h₀ (actualHeat_pos H A B.b).le)
  exact (heat_combination hd.1 h₁ h₂ h₃ (h.forcing_error ht)).trans_eq
    (by unfold l flightHeatCost; ring)

end FoldExit.Inner
