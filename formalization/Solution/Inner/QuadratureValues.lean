module

public import Solution.Inner.FlightDensity

@[expose] public section

/-! # Exact time and field coefficients in the frozen quadratures -/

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

def timeValue (p : Model) (n : ℕ) (g : Chart) (z : Contact) (T b : ℝ) :=
  T + timeMap (frozenSpeed p n g z) (κ p n g z) (cubic p n g z) b

def logEntry (p : Model) (n : ℕ) (g : Chart) (z : Contact) (w : X) :=
  w - (Real.log (scaleAi p n g z*slopeAi*β p n g z/κ p n g z)/κ p n g z) • psi p n g z

def fieldValue (p : Model) (n : ℕ) (g : Chart) (z : Contact) (w : X) (b : ℝ) :=
  logEntry p n g z w +
    slowMap (frozenSpeed p n g z) (frozenDiff p n g z) (κ p n g z) (psi p n g z) b

def slowValue (p : Model) (n : ℕ) (g : Chart) (z : Contact) (w : X) (T b : ℝ) :=
  timeValue p n g z T b • z.V + fieldValue p n g z w b

theorem Flight.quadratures (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (T : ℝ) :
    let g := buildChart ip.rp.fc n
    let d := lastGap g z B
    FoldExit.quadratures p n g z B standardAiry w T
      (timeValue p n g z T d) (slowValue p n g z w T d) := by
  intro g d
  have hd : d ∈ Icc (0:ℝ) d := right_mem_Icc.mpr ((half_pos h.hρ).le.trans h.gap.1)
  have ht := h.frozen hP
  have hs : source p n g (critical g z+0) z.v = slow p n g z.v := by
    rw [add_zero]
    unfold g
    rw [← h.red.contact_low]
    rfl
  unfold FoldExit.quadratures
  dsimp only
  rw [hs,abs_of_pos standardAiry_deriv_pos]
  refine ⟨ht.time.integral hd,ht.slow.integral hd,?_,?_⟩
  · change T+(-1/(κ p n g z*d)-cubic p n g z/κ p n g z^2*Real.log d+
        accumulated (timeDensity (frozenSpeed p n g z) (κ p n g z) (cubic p n g z)) d) =
      T-1/(κ p n g z*d)-cubic p n g z/κ p n g z^2*Real.log d+
        accumulated (timeDensity (frozenSpeed p n g z) (κ p n g z) (cubic p n g z)) d
    ring
  unfold slowValue fieldValue slowMap logEntry slopeAi accumulated slowDensity frozenDiff frozenSpeed
  unfold d lastGap
  abel

end FoldExit.Inner
