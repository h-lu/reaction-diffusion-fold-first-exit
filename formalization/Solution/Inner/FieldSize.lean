module

public import Solution.Inner.TimeSize

@[expose] public section

/-! # Rank-independent bounds for the renormalized slow quadrature -/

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

def slowCoefficientSize (A : OperatorWindow ip) (ρ M K C L R N P Q : ℝ) :=
  let W := A.Gbound*(5/4)
  clockSize ρ K C L R N*M+
    ((Q+4*normCost K C R*W)+(4*|Real.log (ρ/2)| * W+slowDensityCost N (sourceCost A P) W))

lemma Flight.entry_size (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hw : ‖w‖ ≤ Q) :
    ‖logEntry p n (buildChart ip.rp.fc n) z w‖ ≤ Q+4*normCost K C R*(A.Gbound*(5/4)) := by
  have hp := (pow_pos h.powers.pos 16).trans_le h.toDeparture.inside
  have hu := h.estimates.coeff
  have hs := abs_ratio (h.jets.normalization hp hu h.control) hu.fold.1
  exact (norm_sub_le _ _).trans (add_le_add hw (scaled_size hs h.psi_bound))

lemma Flight.slow_size (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (hc : (ScalarData.ofContact ip.rp.fc n z w).poleLimit T)
    (hw : ‖w‖ ≤ Q) :
    let g := buildChart ip.rp.fc n
    ‖slowValue p n g z w T (lastGap g z B)‖ ≤ slowCoefficientSize A B.ρ M K C L R N P Q := by
  intro g
  have hi := density_size (h.frozen hP).slow ⟨(half_pos h.hρ).trans_le h.gap.1,h.gap.2⟩
  have hl := abs_ratio (last_log h.hρ h.gap) (h.frozen hP).fold.1
  have ht := scaled_size (h.time_size hP hc) (h.uniform.terminal h.red h.hb.1)
  exact (norm_add_le _ _).trans (add_le_add ht ((norm_add_le _ _).trans
    (add_le_add (h.entry_size hw) ((norm_add_le _ _).trans
      (add_le_add (scaled_size hl h.psi_bound) hi)))))

end FoldExit.Inner
