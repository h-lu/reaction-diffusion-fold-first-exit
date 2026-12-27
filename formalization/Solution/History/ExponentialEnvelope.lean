module

public import Solution.History.ImpulseEstimate

public section

/-! # An integrable majorant on the whole negative half-line -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.History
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
open FoldExit.PoleData
variable {D₁ D₂ : ℝ → ℝ}
variable {J : Quadrature.Bounds d₀}
variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {f₁ f₂ : ℝ → W₀}
open FoldExit.Quadrature
variable {o : ℝ → ℝ} {Z₀ : ℝ → ℝ → X} {z₀ : Test d₀}
open FoldExit.Outgoing
variable {D₀' : Tracks d₀ f}
variable (D : Tracks d₀ f)
variable {L₁ L₂ : ℝ → X →L[ℝ] X}

lemma exp_linear (ha : 0 < a) (ht : 0 ≤ t) :
    1+t ≤ (1+a⁻¹)*Real.exp (a*t) := by
  have he := Real.add_one_le_exp (a*t)
  have h₁ := (Real.one_le_exp_iff.mpr (mul_nonneg ha.le ht))
  have h₂ : t ≤ a⁻¹*Real.exp (a*t) := by
    rw [le_inv_mul_iff₀ ha]
    linarith only [he]
  rw [add_mul,one_mul]
  exact add_le_add h₁ h₂

lemma exp_quadratic (ha : 0 < a) (hs : s ≤ 0) :
    Real.exp (a*s)*(1+ -s)^2 ≤ Real.exp (a/2*s)*(1+(a/4)⁻¹)^2 := by
  have ht := neg_nonneg.mpr hs
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (exp_linear (show 0 < a/4 by positivity) ht) 2) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,mul_comm _ ((Real.exp _)^2),← mul_assoc,
    sq (Real.exp _),← Real.exp_add,← Real.exp_add,
    show a*s+(a/4* -s+a/4* -s)=a/2*s by ring]

lemma envelope (ha : 0 < a) (hs : s ≤ 0) (hA : 0 < A) (hC : 0 < C) (hr : 0 ≤ r) :
    Real.exp (a*s)*(A*(r*(1+ -s))+(-s)*(C*(r*(1+ -s)))) ≤
      Real.exp (a/2*s)*(((1+(a/4)⁻¹)^2*(A+C))*r) := by
  have ht := neg_nonneg.mpr hs
  refine le_trans (b:=Real.exp (a*s)*(1+ -s)^2*((A+C)*r)) ?_ ?_
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have he : A+ -s*C ≤ (1+ -s)*(A+C) := by
      nlinarith only [hC,mul_nonneg ht hA.le]
    exact le_trans (le_of_eq (by ring : A*(r*(1+ -s))+ -s*(C*(r*(1+ -s))) =
      (A+ -s*C)*(r*(1+ -s)))) ((mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_right (exp_quadratic ha hs) (by positivity :
    0 ≤ (A+C)*r)).trans_eq (by ring)

theorem impulse_error (J : Bounds d₀) :
    ∃ K > (0:ℝ), ∀ z : Test d₀, ∀ s ≤ 0,
      ‖D.impulse z z.n s 0-D.impulse z 0 s 0‖ ≤ Real.exp (exponent p/2*s)*(K*z.rate) := by
  obtain ⟨A,hA,ha⟩ := (force_pair D J).pair
  obtain ⟨C,hC,hc⟩ := op_error D J
  have hp := exp_pos ip.rp.fc.fb.hL
  refine ⟨(1+(exponent p/4)⁻¹)^2*(A+C),by positivity,?_⟩
  intro z s hs
  let i : Past d₀ := ⟨z,s,hs⟩
  have h₀ := (test_pos z).le
  have hi := i.rate_le
  refine le_trans ?_ (envelope hp hs hA hC h₀)
  exact impulse_bound (D.flow z z.n) (D.flow z 0) (D.evolves z z.n s hs)
    (D.evolves z 0 s hs) (D.zero z z.n hs) (D.zero z 0 hs) hs (ha i).2.2
    (mul_nonneg hC.le (h₀.trans hi)) (fun x hx => hc ⟨⟨z,x,hx.2⟩,s,hx.1⟩)

end FoldExit.History
