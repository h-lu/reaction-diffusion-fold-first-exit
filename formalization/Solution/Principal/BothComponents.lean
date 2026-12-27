module

public import Solution.Principal.ScalarRemainder

@[expose] public section

/-! # Bounding both normalized sources with the common scalar error -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Principal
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

def budget (hl : 0 < p.L) (m : Family) (x y : Input) (fast : Bool) (d n j : ℕ) (α ε T : ℝ) :=
  let a := frequency p fast n ε
  let r := m.run 0 ε x
  let f := pulseProfile (shape hl j) (along p (weight p fast d p.f) ε r T a)
  let g := pulseProfile (Sampling.mix hl j) (along p (weight p fast d p.g) ε r T a)
  Coupling.sourceCost hl (depth p d) m x y ε (unitChange p fast d p.h n α ε) a f g

lemma projected (hl : 0 < p.L) (m : Family) (x y : Input) (fast : Bool) (d n j : ℕ)
    (σ ε T t : ℝ) :
    let a := frequency p fast n ε
    let g := pulseProfile (Sampling.mix hl j) (along p (weight p fast d p.g) ε (m.run 0 ε x) T a)
    ‖lower p k (difference σ (remainG hl m x y ε) (concentrate ε a g) t)‖ ≤
      ‖lower p k (σ⁻¹ • raw hl p.g m x y ε t - approx hl p.g m x fast d n j ε T t)‖ := by
  dsimp only [difference,approx,modeled,concentrate,pulseProfile,Sampling.mix,
    ContinuousLinearMap.comp_apply,shape]
  rw [actual_g hl,← map_smul QCLM,← map_smul QCLM,← map_smul QCLM,← map_sub,
    QCLM_eq_Q,lower_Q]
  exact norm_Q_le _

lemma budget_majorant (H : Motion h x y ε T) (fast : Bool) (d n j : ℕ) (α : ℝ) :
    Majorant T (budget ip.rp.fc.fb.hL m x y fast d n j α ε T) := by
  apply bill_majorant H
  · apply continuous_concentrate
    have hf := along_cont H (weight_regular h.W.region h.W.region.fast fast d) (frequency p fast n ε)
    unfold pulseProfile
    fun_prop
  apply continuous_concentrate
  have hg := along_cont H (weight_regular h.W.region h.W.region.slow fast d) (frequency p fast n ε)
  unfold pulseProfile
  fun_prop

lemma budget_bound (H : Motion h x y ε T) (hn : 0 < n) (ha : 0 < α) (ht : t ∈ Icc 0 T)
    (hf : ‖react p (weight p fast d p.f) ε ((m.run 0 ε x).u t) ((m.run 0 ε x).v t)‖ ≤ A)
    (hg : ‖react p (weight p fast d p.g) ε ((m.run 0 ε x).u t) ((m.run 0 ε x).v t)‖ ≤ C)
    (j : ℕ) :
    let hl := ip.rp.fc.fb.hL
    let σ := unitChange p fast d p.h n α ε
    budget hl m x y fast d n j α ε T t ≤
      σ⁻¹ * (errorSize hl p.f m x y fast d n j α ε t + errorSize hl p.g m x y fast d n j α ε t) +
        (cost p 0*A + cost p 0*C) * spill p n j ε (frequency p fast n ε) t := by
  intro hl σ
  have hk : 2 ≤ depth p d := by unfold depth; omega
  have h₁ := scalar_error hl h.hh hn ha H.param.1 ht hk hf y j
  have h₂ := scalar_error hl h.hh hn ha H.param.1 ht hk hg y j
  rw [mul_add,add_mul,add_add_add_comm]
  unfold budget Coupling.sourceCost bill
  refine add_le_add ?_ ((projected hl m x y fast d n j _ _ _ _).trans h₂)
  rw [difference,actual_f hl]
  exact h₁

end FoldExit.Principal
