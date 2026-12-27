module

public import Solution.Inner.MatchedField

@[expose] public section

/-! # The slow field with the full exit-time displacement -/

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

def fieldApprox (p : Model) (n : ℕ) (g : Chart) (z : Contact) (e : ℝ) (v : X) :=
  z.v + (η e^2*delay p n g z standardAiry) • z.V +
    (e*ell e) • FoldExit.Y p n g z + e • v

lemma field_residue_exit (he : 0 < e) (hh : avg (r.u r.t) = B.ρ) (T : ℝ) :
    let d := lastGap g z B
    r.v r.t - fieldApprox p n g z e (slowValue p n g z w T d) =
      fieldResidue p n g z w r e r.t +
        (e*r.t-timeApprox p n g z e (timeValue p n g z T d)) • z.V := by
  intro d
  rw [field_residue_eq he,show offset g z r r.t=d by unfold offset d lastGap; rw [hh]]
  unfold fieldApprox FoldExit.Y slowValue timeApprox
  module

def fieldErrorCost (A : OperatorWindow ip) (K C L N P Y d M l : ℝ) :=
  incrementCost K C Y d+initialFieldCost A K C L N P+timeError K C L N l*M

theorem Flight.exit_field (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (hc : (ScalarData.ofContact ip.rp.fc n z w).poleLimit T)
    (hz : HeatBounds p z (psi p n (buildChart ip.rp.fc n) z) w a Y) :
    let g := buildChart ip.rp.fc n
    let d := lastGap g z B
    let l := flightCost S J B.ρ M A U
    let D₀ := heatFlight S J B.ρ M U Y H A K
    ‖r.v r.t-fieldApprox p n g z e (slowValue p n g z w T d)‖ ≤
      fieldErrorCost A K C L N P Y D₀ M l*e*a^6 := by
  intro g d l D₀
  let s := flightStart ip n z w e a
  let F₀ := fieldResidue p n g z w r e
  have hi : ‖F₀ r.t-F₀ s‖ ≤ incrementCost K C Y D₀*e*a^6 := by
    unfold F₀ fieldResidue
    rw [sub_sub_sub_cancel_right]
    exact h.increment hP hz
  have hv := (norm_le_norm_sub_add (F₀ r.t) (F₀ s)).trans (add_le_add hi (h.field_entry hP))
  have ht := h.exit_time hP hc
  have hm := mul_le_mul ht (h.uniform.terminal h.red h.hb.1) (norm_nonneg _)
    ((abs_nonneg _).trans ht)
  rw [field_residue_exit h.he.1 h.hit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (add_le_add hv hm).trans_eq (by unfold fieldErrorCost D₀ l; ring)

end FoldExit.Inner
