module

public import Solution.Inner.ExitTerms

@[expose] public section

/-! # The full remainder in the prescribed sum of component norms -/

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

def exitError {b : ℝ} (S : StripData ip D b) (J : LagRates) (ρ M U K C L N P Y : ℝ)
    (H : SpatialWindow ip) (A : OperatorWindow ip) :=
  let l := flightCost S J ρ M A U
  let D₀ := heatFlight S J ρ M U Y H A K
  let F := fieldErrorCost A K C L N P Y D₀ M l
  let G := normalExitCost S J ρ M U K N H A
  timeError K C L N l + F + fastErrorCost U (slowSize S J ρ M A) F G

theorem Flight.residual (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (hc : (ScalarData.ofContact ip.rp.fc n z w).poleLimit T)
    (hz : HeatBounds p z (psi p n (buildChart ip.rp.fc n) z) w a Y)
    (hZ : DriftResponse ip.rp.fc n z B o Z (driftBound A U M)) (ha : 16*a^16 ≤ B.ρ/2) :
    let g := buildChart ip.rp.fc n
    let t := exitTerms p n g z B (exitThird p n g z B w T Z)
    size (r.exit e-t.approx e) ≤ exitError S J B.ρ M U K C L N P Y H A*e^(17/16:ℝ) := by
  intro g t
  unfold t
  rw [exit_approx,h.powers.target,exitError]
  rw [add_mul,add_mul,← mul_assoc _ e,← mul_assoc _ e,← mul_assoc _ e]
  exact add_le_add (add_le_add (h.exit_time hP hc) (h.exit_field hP hc hz))
    (h.exit_fast hP hc hz hZ ha)

end FoldExit.Inner
