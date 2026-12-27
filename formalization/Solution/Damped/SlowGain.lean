module

public import Solution.Damped.SlowCost

@[expose] public section

/-! # A uniform two-power gain for the weak slow remainder -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Damped
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.LocalFlow FoldExit.Tails FoldExit.Dual FoldExit.Leakage
open FoldExit.Span FoldExit.Shift FoldExit.Sensitivity FoldExit.Injection
open FoldExit.Deep FoldExit.Kick FoldExit.Kernel FoldExit.Convolution MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {W : Sensitivity.Domain ip B m} {r : Run}
  {u v w z u₀ v₀ : X} {U V f g : ℝ → X} {R S : ℝ → ℝ}
  {e l h₁ : ℕ → ℝ} {ys : ℕ → Input} {N : ℕ → ℕ} {fast : Bool}
  {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X}
  {P₁ P₂ : ℕ → ℝ → X →L[ℝ] X}
variable {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}
variable {hl : 0 < p.L}
open FoldExit.Coupling FoldExit.FirstVariation FoldExit.SmoothInput
variable {φ : Reaction} {lam : Option ℝ} {r₀ : ℝ} {ts : ℕ → ℝ}
variable {φ₀ : ℕ → ℕ}
open FoldExit.Background
variable {ψ : Reaction} {Z : X →L[ℝ] X}
open FoldExit.Principal
variable {z₀ : ℝ × ℝ} {u' v' ξ η : X}
variable {w' : X} {c₀ : ℝ}
open FoldExit.Expansion
variable {D₀ : ℝ}
variable {A₀ : Constants h x}

def Constants.slowCost (A : Constants h x) (α : ℝ) :=
  returnCost A.factor A.L * (2 + A.bulkCost α * shellCost h)

lemma Constants.slow_pos (A : Constants h x) (ha : 0 ≤ α) : 0 < A.slowCost α :=
  mul_pos (returnCost_pos A.factor_pos A.lip)
    (add_pos (by norm_num) (mul_pos (A.bulk_pos ha) (shellCost_pos _)))

lemma Pulse.initial (P : Pulse A₀ y ε T d n j α) : initialU p x y = 0 := by
  rw [P.wave.input,(pair_initial h.hh).1]
  rfl

lemma Pulse.weak (P : Pulse A₀ y ε T d n j α) (ht : t ∈ Icc 0 T) :
    ‖Dual.lower p 3 (Injection.dv m x y ε t - packet p false n j α ε t)‖ ≤
      A₀.slowCost α * waveAmp p n α / (μ p n)^2 := by
  obtain ⟨hz,hz'⟩ := P.wave.budget 2
  have hm := one_pos.trans_le P.wave.large.full
  have ha := height_nn p p.h n P.wave.amp
  have hk := A₀.bulk_pos P.wave.amp
  have h₁ := P.bound.slow_return hz P.initial A₀.large P.short ht
  have he := (pure_heat P.wave ht.1).2
  simp only [freeV,Bool.false_eq_true,ite_false] at he
  rw [he,mass_left] at h₁
  simp only [duration,Bool.false_eq_true,ite_false,waveSize,Real.sqrt_sq (q_pos p n).le] at hz' h₁
  have h₂ := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha) hm
    (show μ p n ≤ q p n from le_add_of_nonneg_left zero_le_one)
  refine h₁.trans ((mul_le_mul_of_nonneg_left (add_le_add (hz'.trans
    (mul_le_mul_of_nonneg_right h₂ (one_div_pos.mpr hm).le))
    (mul_le_mul_of_nonneg_left (shell_mass P.wave) (div_pos hk hm).le))
    (returnCost_pos A₀.factor_pos A₀.lip).le).trans_eq ?_)
  unfold Constants.slowCost waveAmp
  ring

end FoldExit.Damped
