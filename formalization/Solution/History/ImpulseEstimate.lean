module

public import Solution.History.DifferentFlows

public section

/-! # Integration against the damped propagator up to the final section -/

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

lemma difference_final (h₁ : StableFlow p n L₁) (h₂ : StableFlow p k L₂)
    (hu : Evolves p n L₁ s u U) (hv : Evolves p k L₂ s v V)
    (hu₀ : avg u = 0) (hv₀ : avg v = 0) (hs : s ≤ 0)
    (hc : ContinuousOn G (Icc s 0)) (hb : ∀ x ∈ Icc s 0, ‖L₁ x (V x)-L₂ x (V x)‖ ≤ G x) :
    ‖U 0-V 0‖ ≤ Real.exp (μ p 1/2*s)*‖u-v‖ +
      ∫ x in s..0, Real.exp (μ p 1/2*x)*G x := by
  let w := fun x => Real.exp (μ p 1*x)*‖U x-V x‖
  let g := fun x => Real.exp (μ p 1*x)*G x
  have hw : ContinuousOn w (Icc s 0) := ContinuousOn.mul (by fun_prop) (hu.cont.sub hv.cont).norm
  have hg : ContinuousOn g (Icc s 0) := ContinuousOn.mul (by fun_prop) hc
  have he := gronwall_forcing_exp (A:=Real.exp (μ p 1*s)*‖u-v‖) hs (half_pos h₁.gap) hw hg (by
    intro t ht
    have hy := mul_le_mul_of_nonneg_left (difference_decay h₁ h₂ hu hv hu₀ hv₀ ht hc hb)
      (Real.exp_pos (μ p 1*t)).le
    rw [mul_add,← mul_assoc,← Real.exp_add,show μ p 1*t+ -μ p 1*(t-s)=μ p 1*s by ring,
      ← intervalIntegral.integral_const_mul] at hy
    have hr : Icc s t ⊆ Icc s 0 := Icc_subset_Icc_right ht.2
    rw [add_assoc,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      ((hg.mono hr).intervalIntegrable_of_Icc ht.1)
      (((hw.mono hr).intervalIntegrable_of_Icc ht.1).const_mul _)]
    refine hy.trans_eq (congrArg (_+·) (intervalIntegral.integral_congr ?_))
    intro x _
    dsimp only [g,w]
    rw [← mul_assoc,← Real.exp_add,show μ p 1*t+ -μ p 1*(t-x)=μ p 1*x by ring]
    ring) 0 (right_mem_Icc.mpr hs)
  simp only [w,g,mul_zero,Real.exp_zero,one_mul] at he
  refine he.trans_eq (congrArg₂ (·+·) ?_ (intervalIntegral.integral_congr ?_))
  · rw [← mul_assoc,← Real.exp_add,show μ p 1/2*(0-s)+μ p 1*s=μ p 1/2*s by ring]
  intro x _
  dsimp only
  rw [← mul_assoc,← Real.exp_add,show μ p 1/2*(0-x)+μ p 1*x=μ p 1/2*x by ring]

lemma impulse_bound (h₁ : StableFlow p n L₁) (h₂ : StableFlow p k L₂)
    (hu : Evolves p n L₁ s u U) (hv : Evolves p k L₂ s v V)
    (hu₀ : avg u = 0) (hv₀ : avg v = 0) (hs : s ≤ 0)
    (ha : ‖u-v‖ ≤ A) (hc : 0 ≤ C)
    (hb : ∀ x ∈ Icc s 0, ‖L₁ x (V x)-L₂ x (V x)‖ ≤ Real.exp (-(exponent p)*(x-s))*C) :
    ‖U 0-V 0‖ ≤ Real.exp (exponent p*s)*(A+(-s)*C) := by
  have hp := h₁.gap
  have hn : 0 < exponent p := by unfold exponent; positivity
  have hr := difference_final h₁ h₂ hu hv hu₀ hv₀ hs (by fun_prop) hb
  rw [mul_add]
  refine hr.trans (add_le_add (mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_right (by unfold exponent; linarith only [hp]) hs))
      ha (norm_nonneg _) (Real.exp_pos _).le) ?_)
  refine le_trans (b:=∫ _ in s..(0:ℝ), Real.exp (exponent p*s)*C) ?_ (le_of_eq ?_)
  · refine intervalIntegral.integral_mono_on hs (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const ?_
    intro x hx
    rw [← mul_assoc,← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hc
    have hv' : μ p 1/2=2*exponent p := by unfold exponent; ring
    rw [hv']
    linarith only [mul_nonpos_of_nonneg_of_nonpos hn.le hx.2]
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

end FoldExit.History
