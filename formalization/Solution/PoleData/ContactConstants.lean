module

public import Solution.PoleData.ParameterComparison

@[expose] public section

/-! # The Airy time coefficient for the selected expansion -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.PoleData
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ} {rank : ι → ℕ}
open FoldExit.ExitData FoldExit.AiryPole

abbrev data (Q : Selection h f) (z : Test d₀) (k : ℕ) :=
  ScalarData.ofContact ip.rp.fc k (stage z k) (star Q z.toTrial k)

abbrev limit (Q : Selection h f) (z : Test d₀) (k : ℕ) := (Q.item k z.x).pole

abbrev curvature (z : Test d₀) (k : ℕ) := κ p k (chart ip k) (stage z k)
abbrev rateAt (z : Test d₀) (k : ℕ) := ν p k (chart ip k) (stage z k)
abbrev cubicAt (z : Test d₀) (k : ℕ) := cubic p k (chart ip k) (stage z k)

lemma curvature_pair (F : Upper.Context h) (d₀ : RangeData h) :
    positivePair Test.rate (fun z : Test d₀ => curvature z z.n) (fun z => curvature z 0) := by
  obtain ⟨d⟩ := clocks_exist h
  have hk := (sample_constants h F.box.path (p.h+1)).1
  obtain ⟨A,hA,ha⟩ := hk.lower
  exact ⟨test_compare d₀ (d.compare hk.bounds),A,hA,fun z => ha (d.sample z.toTrial)⟩

lemma rate_pair (F : Upper.Context h) (d₀ : RangeData h) :
    positivePair Test.rate (fun z : Test d₀ => rateAt z z.n) (fun z => rateAt z 0) := by
  obtain ⟨d⟩ := clocks_exist h
  have hv := (sample_constants h F.box.path (p.h+1)).2
  obtain ⟨A,hA,ha⟩ := hv.lower
  exact ⟨test_compare d₀ (d.compare hv.bounds),A,hA,fun z => ha (d.sample z.toTrial)⟩

lemma cubic_pair (d₀ : RangeData h) :
    paired Test.rate (fun z : Test d₀ => cubicAt z z.n) (fun z => cubicAt z 0) := by
  obtain ⟨d⟩ := clocks_exist h
  exact test_compare d₀ (d.compare (sample_mean h (p.h+1)).2)

lemma contact_related (F : Upper.Context h) (d₀ : RangeData h) (Q : Selection h f) :
    Related Test.rate (fun z : Test d₀ => data Q z z.n) (fun z => data Q z 0) :=
  ⟨curvature_pair F d₀,rate_pair F d₀,cubic_pair d₀,test_mixed d₀,
    test_Av (test_slope F d₀).1 (test_slope F d₀).2,
    test_Av (star_pair F d₀ Q) (star_regular F Q d₀),response_pair d₀⟩

theorem pole_pair (F : Upper.Context h) (d₀ : RangeData h) (Q : Selection h f) :
    paired Test.rate (fun z : Test d₀ => limit Q z z.n) (fun z => limit Q z 0) :=
  (contact_related F d₀ Q).limits (fun z => (Q.spec z.n _ z.member).2.2.1)
    (fun z => (Q.spec 0 _ z.member).2.2.1)

end FoldExit.PoleData
