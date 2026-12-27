module

public import Solution.History.PastSmoothing

@[expose] public section

/-! # Recovering exponential decay by interpolation in space -/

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

def exponent (p : Model) := μ p 1/4

lemma exp_pos (hL : 0 < p.L) : 0 < exponent p := by
  have := mu_pos hL (show 0 < (1:ℕ) by decide)
  unfold exponent
  positivity

lemma sob_restore (hb : Sob p (j+j) w C)
    (hv : ‖w‖ ≤ Real.exp (-(μ p 1/2)*t)*A) :
    Sob p j (Real.exp (exponent p*t) • w) (Real.sqrt (A*C)) := by
  refine (sob_smul (sob_midpoint hv hb) _).mono (le_of_eq ?_)
  rw [abs_of_pos (Real.exp_pos _),← Real.sqrt_sq (Real.exp_pos (exponent p*t)).le,
    ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  rw [sq,← Real.exp_add,← mul_assoc,← mul_assoc,← Real.exp_add,
    show exponent p*t+exponent p*t+ -(μ p 1/2)*t=0 by unfold exponent; ring,
    Real.exp_zero,one_mul]

abbrev restored (i : Pulse d₀) := Real.exp (exponent p*(i.t-i.start)) • emitted D i

lemma restored_regular (J : Bounds d₀) : regularFamily p (restored D) := by
  have hr := emitted_regular D J
  obtain ⟨A,hA,ha⟩ := (force_pair D J).full 0
  apply regular_of
  intro j
  obtain ⟨C,hC,hc⟩ := hr (j+j)
  refine ⟨Real.sqrt (A*C),by positivity,fun i => ?_⟩
  exact sob_restore (hc i) ((pulse_decay D i).trans
    (mul_le_mul_of_nonneg_left (ha i.origin).norm (Real.exp_pos _).le))

lemma Pulse.cost_le (i : Pulse d₀) : i.cost ≤ i.origin.cost :=
  mul_le_mul_of_nonneg_left (add_le_add_right (neg_le_neg i.before) _) (test_pos i.z).le

lemma op_error (J : Bounds d₀) :
    ∃ C > (0:ℝ), ∀ i : Pulse d₀,
      ‖D.op i.z i.rank i.t (emitted D i)-D.op i.z 0 i.t (emitted D i)‖ ≤
        Real.exp (-(exponent p)*(i.t-i.start))*(C*i.origin.cost) := by
  obtain ⟨C,hC,hc⟩ := (op_compare D J Pulse.toPast (restored_regular D J)).pair
  refine ⟨C,hC,fun i => ?_⟩
  have he := (hc i).2.2.trans (mul_le_mul_of_nonneg_left i.cost_le hC.le)
  dsimp only [restored] at he
  rw [map_smul,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at he
  rw [neg_mul,Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
  exact he

end FoldExit.History
