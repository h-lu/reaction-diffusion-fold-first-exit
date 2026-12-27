module

public import Solution.History.ExponentialEnvelope

public section

/-! # Terminal response and the full third coefficient in the product sum norm -/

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

theorem integral_error (J : Bounds d₀) :
    ∃ A > (0:ℝ), ∀ z : Test d₀,
      ‖(∫ t in Iic 0, D.impulse z z.n t 0) - (∫ t in Iic 0, D.impulse z 0 t 0)‖ ≤ A*z.rate := by
  obtain ⟨K,hK,hk⟩ := impulse_error D J
  have hp := half_pos (exp_pos ip.rp.fc.fb.hL)
  refine ⟨(exponent p/2)⁻¹*K,by positivity,fun z => ?_⟩
  have hv := (integrableOn_exp_mul_Iic hp 0).mul_const (K*z.rate)
  rw [← integral_sub (D.integral z z.n) (D.integral z 0)]
  refine (norm_integral_le_of_norm_le hv (ae_restrict_of_forall_mem measurableSet_Iic
    (fun t ht => hk z t ht))).trans_eq ?_
  rw [integral_mul_const,integral_exp_mul_Iic hp,mul_zero,Real.exp_zero,one_div,mul_assoc]

theorem fast_error (J : Bounds d₀) (Q : Selection h f) (D : Tracks d₀ f) :
    ∃ A > (0:ℝ), ∀ z : Test d₀, ‖(f z.n z.x).2.2-(f 0 z.x).2.2‖ ≤ A*z.rate := by
  obtain ⟨K,hK,hk⟩ := integral_error D J
  obtain ⟨L,hL,hl⟩ := (terminal_section J Q).pair
  refine ⟨L+K,add_pos hL hK,fun z => ?_⟩
  rw [D.value z z.n,D.value z 0,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hl z).2.2 (hk z))

theorem third_error (J : Bounds d₀) (Q : Selection h f) (hf : expansion p B m standardAiry f E') :
    ∃ A > (0:ℝ), ∀ z : Test d₀, size (f z.n z.x-f 0 z.x) ≤ A*z.rate := by
  obtain ⟨D⟩ := tracks_exist d₀ hf
  obtain ⟨C,hC,hc⟩ := arrival_pair J Q
  obtain ⟨K,hK,hk⟩ := Quadrature.terminal_pair J Q
  obtain ⟨L,hL,hl⟩ := fast_error J Q D
  refine ⟨C+K+L,by positivity,fun z => ?_⟩
  change |(f z.n z.x).1-(f 0 z.x).1| + ‖(f z.n z.x).2.1-(f 0 z.x).2.1‖ +
    ‖(f z.n z.x).2.2-(f 0 z.x).2.2‖ ≤ _
  rw [arrival_eq Q z z.n,arrival_eq Q z 0,terminal_eq Q z z.n,terminal_eq Q z 0,
    add_mul,add_mul]
  exact add_le_add (add_le_add (hc z).2.2 (hk z).2.2) (hl z)

end FoldExit.History
