module

public import Solution.Inner.TrialContinuity

@[expose] public section

/-! # Select the observation constants before the rank and the initial data -/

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

structure Costs {b : ℝ} (S : StripData ip D b) (J : LagRates) (ρ M : ℝ)
    (H : SpatialWindow ip) (A : OperatorWindow ip) (C R E U L P K : ℝ) : Prop where
  mean : meanCost S J ρ ≤ K
  entry : E ≤ K
  speed : C ≤ K
  velocity : C*M ≤ K
  slope : C*(A.Gbound*(5/4)) ≤ K
  star : C*R ≤ K
  stable : readoutCost A M ≤ K
  linear : C*slowSize S J ρ M A ≤ K
  square : C*(slowSize S J ρ M A)^2 ≤ K
  mixed : C*(1+R+A.Gbound*(5/4)) ≤ K
  step : A.Fbound*max 1 S.Y+readoutCost A M ≤ K
  response : responseCost S J ρ M U H A ≤ K
  initialHeat : 3*P ≤ K
  derivHeat : 2*P+freezeCost S J ρ M U A ≤ K
  source : sourceCost A L ≤ K
  psi : A.Gbound*(5/4) ≤ K

lemma uniform_costs {b : ℝ} (S : StripData ip D b) (J : LagRates) (ρ M : ℝ)
    (H : SpatialWindow ip) (A : OperatorWindow ip) (C R E U L P : ℝ) :
    ∀ᶠ K in atTop, Costs S J ρ M H A C R E U L P K := by
  filter_upwards [eventually_ge_atTop (meanCost S J ρ),
    eventually_ge_atTop (E),
    eventually_ge_atTop (C),
    eventually_ge_atTop (C*M),
    eventually_ge_atTop (C*(A.Gbound*(5/4))),
    eventually_ge_atTop (C*R),
    eventually_ge_atTop (readoutCost A M),
    eventually_ge_atTop (C*slowSize S J ρ M A),
    eventually_ge_atTop (C*(slowSize S J ρ M A)^2),
    eventually_ge_atTop (C*(1+R+A.Gbound*(5/4))),
    eventually_ge_atTop (A.Fbound*max 1 S.Y+readoutCost A M),
    eventually_ge_atTop (responseCost S J ρ M U H A),
    eventually_ge_atTop (3*P),
    eventually_ge_atTop (2*P+freezeCost S J ρ M U A),
    eventually_ge_atTop (sourceCost A L),
    eventually_ge_atTop (A.Gbound*(5/4))]
    with K h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩

lemma heat_constant (J : LagRates) (A : OperatorWindow ip) (b M C : ℝ) :
    ∃ P, 2*|3*reducedCost A J b M| ≤ P ∧ 2*psiSize A M ≤ P ∧ 8*|C| ≤ P := by
  obtain ⟨P,hP⟩ := ((eventually_ge_atTop (2*|3*reducedCost A J b M|)).and
    ((eventually_ge_atTop (2*psiSize A M)).and (eventually_ge_atTop (8*|C|)))).exists
  exact ⟨P,hP⟩

end FoldExit.Inner
