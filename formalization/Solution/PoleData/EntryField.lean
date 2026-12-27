module

public import Solution.PoleData.ContactConstants

@[expose] public section

/-! # Comparison and regularity at entry to the outgoing quadrature -/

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

abbrev entryFactor (z : Test d₀) (k : ℕ) :=
  Real.log (scaleAi p k (chart ip k) (stage z k)*slopeAi*
    FoldExit.β p k (chart ip k) (stage z k)/curvature z k)/curvature z k

lemma log_identity {k : ℝ} (hk : 0 < k) (ht : 0 < t) :
    Real.log (2*Real.sqrt Real.pi*t^(1/4:ℝ)*slopeAi*t/k)/k =
      (Real.log (2*Real.sqrt Real.pi*slopeAi) + (5/4:ℝ)*Real.log t - Real.log k)/k := by
  have := slopeAi_pos
  rw [Real.log_div (by positivity) hk.ne',Real.log_mul (by positivity) ht.ne',
    Real.log_mul (by positivity) slopeAi_pos.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_rpow ht,Real.log_mul (by positivity) slopeAi_pos.ne']
  ring

lemma factor_pair (F : Upper.Context h) (d₀ : RangeData h) :
    paired Test.rate (fun z : Test d₀ => entryFactor z z.n) (fun z => entryFactor z 0) := by
  have hk := curvature_pair F d₀
  have ht := (hk.mul (rate_pair F d₀)).root
  obtain ⟨A,hA,ha⟩ := hk.lower
  obtain ⟨C,hC,hc⟩ := ht.lower
  have he := (((paired.constant hk.bounds.nn (Real.log (2*Real.sqrt Real.pi*slopeAi))).add
    ((paired.constant hk.bounds.nn (5/4:ℝ)).mul (logs ht))).sub (logs hk)).div hk
  exact he.congr (fun z => (log_identity (hA.trans_le (ha z).1) (hC.trans_le (hc z).1)).symm)
    (fun z => (log_identity (hA.trans_le (ha z).2) (hC.trans_le (hc z).2)).symm)

abbrev entry (Q : Selection h f) (z : Test d₀) (k : ℕ) :=
  logEntry p k (chart ip k) (stage z k) (star Q z.toTrial k)

theorem entry_pair (F : Upper.Context h) (d₀ : RangeData h) (Q : Selection h f) :
    SmoothPair p Test.rate (fun z : Test d₀ => entry Q z z.n) (fun z => entry Q z 0) := by
  have hp : SmoothPair p Test.rate (fun z : Test d₀ => slopeAt ip z.n (stage z z.n))
      (fun z => slopeAt ip 0 (stage z 0)) := ⟨(test_slope F d₀).1,(test_slope F d₀).2⟩
  exact SmoothPair.sub ⟨star_pair F d₀ Q,star_regular F Q d₀⟩ (hp.smul (factor_pair F d₀))

end FoldExit.PoleData
