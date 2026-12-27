module

public import Solution.Inner.FlightForcing

@[expose] public section

/-! # A uniform approximation of the normal component at the actual exit -/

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
variable {Z : ℝ → ℝ → X} {fc : FoldChartParams p}

def normalExitCost {b : ℝ} (S : StripData ip D b) (J : LagRates) (ρ M U K N : ℝ)
    (H : SpatialWindow ip) (A : OperatorWindow ip) :=
  (64*N/(μ p 1/2))*(S.Y+driftBound A U M/(μ p 1/2))+normalForce S J ρ M U K N H A/(μ p 1/2)

theorem Flight.normal_bound (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (hZ : DriftResponse ip.rp.fc n z B o Z (driftBound A U M))
    (ha : 16*a^16 ≤ B.ρ/2) :
    ‖normalPath (buildChart ip.rp.fc n) r e r.t-terminalResponse Z‖ ≤
      normalExitCost S J B.ρ M U K N H A*a^12 := by
  let g := buildChart ip.rp.fc n
  let l := relativeStart ip n z w e a r
  have hf := h.forced hP hZ.orbit
  have hc := hf.compare hZ.flow (hZ.path.regular.2.comp hZ.orbit.continuous hZ.orbit.maps)
    (fun _ hs => hZ.source hs) hZ.forces hZ.evolution hZ.integral
  have hr := (h.relative_data (left_mem_Icc.mpr hf.start)).2.2
  have hh : 0 ≤ driftBound A U M := (norm_nonneg _).trans (hZ.forces 0 le_rfl)
  have hp := half_pos hZ.flow.gap
  have hd := (h.damping hP ha).trans
    (mul_le_mul_of_nonneg_left (h.powers.order (by decide : 12 ≤ 16))
      (div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans h.rates.one)) hp.le))
  have he : relativeNormal g r e 0 = normalPath g r e r.t := by rw [relativeNormal,zero_add]
  rw [← he]
  refine hc.trans ((add_le_add (mul_le_mul hd (add_le_add hr le_rfl)
    (add_nonneg (norm_nonneg _) (div_nonneg hh hp.le)) ((Real.exp_pos _).le.trans hd))
    le_rfl).trans_eq ?_)
  unfold normalExitCost
  ring

end FoldExit.Inner
