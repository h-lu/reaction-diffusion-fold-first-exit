module

public import Solution.Inner.TransportIncrement

@[expose] public section

/-! # Slow-time derivative of the prescribed field along the measured mean -/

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

def fieldTrial (p : Model) (n : ℕ) (g : Chart) (z : Contact) (r : Run) (w : X) (e θ : ℝ) :=
  (θ-z.T) • z.V + e • (fieldValue p n g z w (offset g z r (θ/e)))

def fieldRate (p : Model) (n : ℕ) (g : Chart) (z : Contact) (r : Run) (t : ℝ) :=
  rateRatio p n g z r t • frozenDiff p n g z (offset g z r t)

lemma Flight.field_derivative (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (ht : θ/e ∈ Icc (flightStart ip n z w e a) r.t) :
    let g := buildChart ip.rp.fc n
    HasDerivAt (fieldTrial p n g z r w e) (z.V+fieldRate p n g z r (θ/e)) θ := by
  intro g
  obtain ⟨hb,hd,_⟩ := h.active ht
  have hs := slowMap_deriv (h.frozen hP).slow hb
  have hx := hd.hasDerivAt.comp θ ((hasDerivAt_id' θ).div_const e)
  have hu := ((hs.const_add (logEntry p n g z w)).scomp θ hx).const_smul e
  have hv := ((hasDerivAt_id' θ).sub_const z.T).smul_const z.V
  refine (hv.add hu).congr_deriv ?_
  have he := h.he.1
  simp only [one_smul,smul_smul,fieldRate,rateRatio]
  unfold g
  congr 2
  field_simp

end FoldExit.Inner
