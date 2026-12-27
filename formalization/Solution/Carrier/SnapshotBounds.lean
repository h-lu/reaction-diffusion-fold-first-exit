module

public import Solution.Carrier.ProfileEstimates

public section

/-! # Error estimates at the actual fast time -/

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

lemma Snapshot.strong (P : Snapshot A₀ y ε T d n j α t) :
    l2 p (refField ip.rp.fc.fb.hL m x n j α ε t) ≤
      waveAmp p n α * (pairCost p A₀.L * Real.exp (-(ε*μ p n*t))) := by
  rw [l2,refField,signal,map_smul,norm_smul,Real.norm_of_nonneg P.amp]
  exact mul_le_mul_of_nonneg_left
    (profile_strong _ (P.fixed.drop (by decide)) P.pos j P.scaled) P.amp

lemma Snapshot.initial (P : Snapshot A₀ y ε T d n j α t) :
    l2 p (refField ip.rp.fc.fb.hL m x n j α ε t) ≤ waveAmp p n α * pairCost p A₀.L :=
  P.strong.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (pair_pos p A₀.lip).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr P.scaled))) P.amp)

lemma Snapshot.weighted (P : Snapshot A₀ y ε T d n j α t) :
    waveAmp p n α * l2 p (refField ip.rp.fc.fb.hL m x n j α ε t) ≤
      pairCost p A₀.L * transientError A₀ n j α ε T t := by
  refine (mul_le_mul_of_nonneg_left P.strong P.amp).trans ?_
  have hh := (P.allow (ε*μ p n*t)).2.2.2.1
  have hk := pair_pos p A₀.lip
  rw [transientError,decay]
  refine (mul_le_mul_of_nonneg_right hh
    (mul_nonneg P.amp (mul_pos hk (Real.exp_pos _)).le)).trans_eq ?_
  ring

lemma Snapshot.weak (P : Snapshot A₀ y ε T d n j α t) :
    ‖Dual.lower p 3 (refField ip.rp.fc.fb.hL m x n j α ε t)‖ ≤
      pairCost p A₀.L * transientError A₀ n j α ε T t := by
  rw [refField,signal,map_smul,norm_smul,Real.norm_of_nonneg P.amp]
  have hm := one_pos.trans_le P.wave.large.full
  have hh := profile_weak ip.rp.fc.fb.hL (P.fixed.drop (by decide)) P.pos j P.scaled
  have h₁ := (le_inv_mul_iff₀ hm).mpr hh
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (P.allow (ε*μ p n*t)).2.1
    (mul_pos (pair_pos p A₀.lip) (Real.exp_pos _)).le)
  refine (mul_le_mul_of_nonneg_left h₂ P.amp).trans_eq ?_
  unfold transientError decay
  ring

lemma Snapshot.speed (P : Snapshot A₀ y ε T d n j α t) :
    l2 p (refSpeed ip.rp.fc.fb.hL m x n j α ε t) ≤
      2 * pairCost p A₀.L * transientError A₀ n j α ε T t := by
  have hm := mul_pos P.wave.param.1 (one_pos.trans_le P.wave.large.full)
  rw [l2,refSpeed,velocity,map_smul,norm_smul,Real.norm_of_nonneg (mul_nonneg hm.le P.amp)]
  have hh := profile_speed ip.rp.fc.fb.hL (P.fixed.drop (by decide)) P.pos P.drift P.scaled
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (P.allow (ε*μ p n*t)).2.2.1 P.amp) hh
    (norm_nonneg _) (mul_nonneg (allowance_nn P.wave A₀ _) P.amp)).trans_eq ?_
  unfold transientError decay
  ring

lemma Snapshot.resolvent (P : Snapshot A₀ y ε T d n j α t) :
    ‖discrepancy p h.W.slope n (refField ip.rp.fc.fb.hL m x n j α ε t)‖ ≤
      transientError A₀ n j α ε T t := by
  rw [refField,signal,map_smul,norm_smul,Real.norm_of_nonneg P.amp]
  exact mul_le_mul_of_nonneg_left ((profile_shift _ _ _ P.pos j P.scaled).trans
    (mul_le_mul_of_nonneg_right (P.allow (ε*μ p n*t)).1 (Real.exp_pos _).le)) P.amp

end FoldExit.Carrier
