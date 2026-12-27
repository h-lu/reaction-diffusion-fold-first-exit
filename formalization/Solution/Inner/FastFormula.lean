module

public import Solution.Inner.SectionSurface

@[expose] public section

/-! # Reconstruction of the physical fast field from the section and its normal -/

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

def nextFast (g : Chart) (z : Contact) (B : Box) (v : X) (Z : ℝ → ℝ → X) :=
  sectionD g z B v+terminalResponse Z

def fastApprox (p : Model) (n : ℕ) (g : Chart) (z : Contact) (B : Box) (e : ℝ) (u : X) :=
  g.U B.ρ z.v + (η e^2*delay p n g z standardAiry) • sectionD g z B z.V +
    (e*ell e) • sectionD g z B (FoldExit.Y p n g z) + e • u

lemma fast_formula (he : 0 < e) (hh : avg (r.u r.t) = B.ρ) (v : X) :
    r.u r.t-fastApprox p n g z B e (nextFast g z B v Z) =
      (g.U B.ρ (r.v r.t)-g.U B.ρ z.v-sectionD g z B (r.v r.t-z.v))+
      sectionD g z B (r.v r.t-fieldApprox p n g z e v)+
      e • (normalPath g r e r.t-terminalResponse Z) := by
  have hu := normal_eq (g:=g) (u:=r.u r.t) (v:=r.v r.t) he
  rw [hh] at hu
  unfold fastApprox nextFast normalPath fieldApprox
  rw [smul_sub e (normal _ _ _ _),← hu]
  simp only [map_add,map_sub,map_smul,smul_add]
  abel

lemma Flight.normal_remainder (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (hZ : DriftResponse ip.rp.fc n z B o Z (driftBound A U M))
    (ha : 16*a^16 ≤ B.ρ/2) :
    ‖e • (normalPath (buildChart ip.rp.fc n) r e r.t-terminalResponse Z)‖ ≤
      |normalExitCost S J B.ρ M U K N H A| * e*a^6 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.he.1,mul_comm _ e,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h.normal_bound hP hZ ha).trans
    (mul_le_mul (le_abs_self _) (h.powers.order (by decide)) (pow_nonneg h.powers.pos.le _)
      (abs_nonneg _))) h.he.1.le

end FoldExit.Inner
