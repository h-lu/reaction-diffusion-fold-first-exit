module

public import Solution.Inner.ExitFast

@[expose] public section

/-! # The prescribed third coefficient and projections of the expansion -/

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

def exitThird (p : Model) (n : ℕ) (g : Chart) (z : Contact) (B : Box)
    (w : X) (T : ℝ) (Z : ℝ → ℝ → X) : Exit :=
  let d := lastGap g z B
  let v := slowValue p n g z w T d
  (timeValue p n g z T d,v,nextFast g z B v Z)

def exitTerms (p : Model) (n : ℕ) (g : Chart) (z : Contact) (B : Box) (y : Exit) : Terms :=
  ⟨(z.T,z.v,g.U B.ρ z.v),second p n g z B standardAiry,logTerm p n g z B,y⟩

theorem Flight.third (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (hc : (ScalarData.ofContact ip.rp.fc n z w).poleLimit T)
    (hZ : DriftResponse ip.rp.fc n z B o Z (driftBound A U M))
    (hw : finitePart p n (buildChart ip.rp.fc n) z x w) :
    let g := buildChart ip.rp.fc n
    FoldExit.third p n g z B standardAiry x (exitThird p n g z B w T Z) :=
  ⟨w,T,hw,h.point.pole_witness h.rates w T h.red.inner_source h.estimates.coeff hc,
    h.quadratures hP T,hZ.correction _⟩

lemma exit_approx (p : Model) (n : ℕ) (g : Chart) (z : Contact) (B : Box) (y : Exit) (e : ℝ) :
    (exitTerms p n g z B y).approx e =
      (timeApprox p n g z e y.1,fieldApprox p n g z e y.2.1,fastApprox p n g z B e y.2.2) := by
  rcases y with ⟨t,v,u⟩
  simp only [Terms.approx,exitTerms,second,logTerm,timeApprox,fieldApprox,fastApprox,
    Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,smul_smul]

lemma Scale.target (h : Scale e a) : e^(17/16:ℝ) = e*a^6 := by
  rw [h.parameter,← Real.rpow_natCast_mul h.pos.le,← pow_add,
    show ((96:ℕ):ℝ)*(17/16:ℝ) = ((96+6:ℕ):ℝ) by norm_num,Real.rpow_natCast]

end FoldExit.Inner
