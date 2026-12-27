module

public import Solution.Inner.FieldSize

@[expose] public section

/-! # A common bound on all four terms of the exit expansion -/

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

def termsSize (A : OperatorWindow ip) (b ρ M U K C L R N P Q : ℝ) :=
  let F := slowCoefficientSize A ρ M K C L R N P Q
  principalSize A b M U K+
    (clockSize ρ K C L R N+F+(U*F+(μ p 1/2)⁻¹*driftBound A U M))

theorem Flight.terms_size (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (hc : (ScalarData.ofContact ip.rp.fc n z w).poleLimit T)
    (hw : ‖w‖ ≤ Q) (hZ : DriftResponse ip.rp.fc n z B o Z (driftBound A U M)) :
    let g := buildChart ip.rp.fc n
    let y := exitThird p n g z B w T Z
    (exitTerms p n g z B y).bound ≤ termsSize A B.b B.ρ M U K C L R N P Q := by
  intro g y
  have hv := h.slow_size hP hc hw
  have hf := (h.section_rate y.2.1).trans (mul_le_mul_of_nonneg_left hv
    (zero_le_one.trans h.surface.one))
  exact add_le_add (h.principal_size y) (add_le_add (add_le_add (h.time_size hP hc) hv)
    ((norm_add_le _ _).trans (add_le_add hf hZ.bound)))

end FoldExit.Inner
