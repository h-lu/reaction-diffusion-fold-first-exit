module

public import Solution.Carrier.IntegratedCarrier

@[expose] public section

/-! # Strong and weak two-tone bounds with a common envelope -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Carrier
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
variable {A₀ : Damped.Constants h x}
open FoldExit.Damped FoldExit.Homogeneous
open FoldExit.Packets hiding packet
variable {hγ : 0 < γ} {z₁ : ℕ → X}

lemma pair_bound (Z : X →L[ℝ] X) (ha : |a| ≤ δ) (hb : |b| ≤ δ) (hA : 0 ≤ A)
    (h₁ : A * ‖Z (tone p n)‖ ≤ K) (h₂ : A * ‖Z (tone p (n+j))‖ ≤ L) :
    A * ‖Z (Packets.packet p n j a b)‖ ≤ (K+L)*δ := by
  rw [Packets.packet,map_add,map_smul,map_smul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hA).trans ?_
  rw [mul_add,add_mul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_comm |a|,mul_comm |b|,← mul_assoc,← mul_assoc]
  exact add_le_add (mul_le_mul h₁ ha (abs_nonneg _) ((by positivity : 0 ≤ A*‖Z (tone p n)‖).trans h₁))
    (mul_le_mul h₂ hb (abs_nonneg _) ((by positivity : 0 ≤ A*‖Z (tone p (n+j))‖).trans h₂))

def pairCost (p : Model) (C : ℝ) := cost p 1*C + cost p 1*C

lemma pair_pos (p : Model) (hc : 0 < C) : 0 < pairCost p C :=
  add_pos (mul_pos (cost_pos _ _) hc) (mul_pos (cost_pos _ _) hc)

lemma pair_strong (hl : 0 < p.L) (hw : Sob p 1 w C) (n j : ℕ) (ha : |a| ≤ δ) (hb : |b| ≤ δ) :
    l2 p (mulXCLM p hl w (Packets.packet p n j a b)) ≤ pairCost p C * δ := by
  have h₀ (i : ℕ) : 1 * ‖((lower p 1).comp (mulXCLM p hl w)) (tone p i)‖ ≤ cost p 1*C := by
    rw [one_mul,ContinuousLinearMap.comp_apply,mulXCLM_apply]
    exact tone_strong hl hw i
  have H := pair_bound (p:=p) (n:=n) (j:=j)
    ((lower p 1).comp (mulXCLM p hl w)) ha hb zero_le_one (h₀ n) (h₀ (n+j))
  simpa only [one_mul,ContinuousLinearMap.comp_apply,pairCost,l2] using H

lemma pair_weak (hl : 0 < p.L) (hw : Sob p 1 w C) (n j : ℕ) (ha : |a| ≤ δ) (hb : |b| ≤ δ) :
    μ p n * ‖lower p 3 (mulXCLM p hl w (Packets.packet p n j a b))‖ ≤ pairCost p C * δ := by
  have h₀ (i : ℕ) : μ p n * ‖((lower p 3).comp (mulXCLM p hl w)) (tone p (n+i))‖ ≤ cost p 1*C := by
    rw [ContinuousLinearMap.comp_apply,mulXCLM_apply]
    exact tone_weak hl hw _ _
  have H := pair_bound (p:=p) (n:=n) (j:=j)
    ((lower p 3).comp (mulXCLM p hl w)) ha hb (mu_nonneg p n) (h₀ 0) (h₀ j)
  simpa only [one_mul,ContinuousLinearMap.comp_apply,pairCost,l2] using H

lemma pair_beat (hl : 0 < p.L) (hγ : 0 < γ) (w : X) (n j : ℕ) (ha : |a| ≤ δ) (hb : |b| ≤ δ) :
    ‖discrepancy p hγ n (mulXCLM p hl w (Packets.packet p n j a b))‖ ≤
      (‖beat hl hγ n 0 w‖ + ‖beat hl hγ n j w‖) * δ := by
  have h₀ (i : ℕ) : 1 * ‖((discrepancy p hγ n).comp (mulXCLM p hl w)) (tone p (n+i))‖ ≤
      ‖beat hl hγ n i w‖ := (one_mul _).le
  have H := pair_bound (p:=p) (n:=n) (j:=j)
    ((discrepancy p hγ n).comp (mulXCLM p hl w)) ha hb zero_le_one (h₀ 0) (h₀ j)
  simpa only [one_mul,ContinuousLinearMap.comp_apply,pairCost,l2] using H

end FoldExit.Carrier
