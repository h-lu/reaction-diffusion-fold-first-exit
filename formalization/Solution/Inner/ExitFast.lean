module

public import Solution.Inner.FastFormula

@[expose] public section

/-! # Uniform exit expansion of the fast component -/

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

def fastErrorCost (U W F G : ℝ) := U*W^2+U*F+|G|

theorem Flight.exit_fast (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (hc : (ScalarData.ofContact ip.rp.fc n z w).poleLimit T)
    (hz : HeatBounds p z (psi p n (buildChart ip.rp.fc n) z) w a Y)
    (hZ : DriftResponse ip.rp.fc n z B o Z (driftBound A U M)) (ha : 16*a^16 ≤ B.ρ/2) :
    let g := buildChart ip.rp.fc n
    let v := slowValue p n g z w T (lastGap g z B)
    let l := flightCost S J B.ρ M A U
    let D₀ := heatFlight S J B.ρ M U Y H A K
    let W := slowSize S J B.ρ M A
    let F := fieldErrorCost A K C L N P Y D₀ M l
    let G := normalExitCost S J B.ρ M U K N H A
    ‖r.u r.t-fastApprox p n g z B e (nextFast g z B v Z)‖ ≤ fastErrorCost U W F G*e*a^6 := by
  intro g v l D₀ W F G
  have hv := (h.section_rate (r.v r.t-fieldApprox p n g z e v)).trans
    (mul_le_mul_of_nonneg_left (h.exit_field hP hc hz) (zero_le_one.trans h.surface.one))
  rw [fast_formula h.he.1 h.hit]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h.section_error hv)) (h.normal_remainder hP hZ ha)).trans_eq
    (by unfold fastErrorCost W F G D₀ l; ring))

end FoldExit.Inner
