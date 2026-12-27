module

public import Solution.Carrier.SnapshotBounds

@[expose] public section

/-! # Both norms of the error from freezing the spatial multiplier -/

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

def gapField (hl : 0 < p.L) (m : Family) (x : Input) (n j : ℕ) (α ε t : ℝ) :=
  (Coupling.actual p ε (m.run 0 ε x) t).second hl (packet p false n j α ε t) -
    refField hl m x n j α ε t

lemma Snapshot.gap_eq (P : Snapshot A₀ y ε T d n j α t) :
    gapField ip.rp.fc.fb.hL m x n j α ε t =
      signal ip.rp.fc.fb.hL (multiplier p m x n ε T (ε*μ p n*t) - settled p m x) n j α ε t := by
  rw [multiplier_at _ _ _ (one_pos.trans_le P.wave.large.full) P.wave.param.1 P.time,
    signal_eq _ h.hh P.pos _ _ _ P.wave.param.1 P.time.1,gapField,refField,
    signal_eq _ h.hh P.pos _ _ _ P.wave.param.1 P.time.1,map_sub,sub_apply]
  rfl

lemma Snapshot.gap (P : Snapshot A₀ y ε T d n j α t) :
    let u := gapField ip.rp.fc.fb.hL m x n j α ε t
    let c := pairCost p 1 * transientError A₀ n j α ε T t
    l2 p u ≤ c ∧ μ p n * ‖Dual.lower p 3 u‖ ≤ c := by
  let s := ε*μ p n*t
  have hs := variation_sob (multiplier_sob P.wave.toMotion A₀ n s) P.fixed
  have hp := profile_strong ip.rp.fc.fb.hL hs P.pos j P.scaled
  have hq := profile_weak ip.rp.fc.fb.hL hs P.pos j P.scaled
  have hb := (P.allow s).2.2.2.2
  have hc := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hb (cost_pos p 1).le)
      (mul_le_mul_of_nonneg_left hb (cost_pos p 1).le)) (Real.exp_pos (-s)).le) P.amp
  dsimp only
  rw [P.gap_eq,signal,l2,map_smul,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg P.amp,
    mul_left_comm (μ p n)]
  have he : waveAmp p n α * (pairCost p (variation A₀.L (multiplier p m x n ε T s)
      (settled p m x)) * Real.exp (-s)) ≤ pairCost p 1 * transientError A₀ n j α ε T t := by
    refine hc.trans_eq ?_
    unfold pairCost transientError decay s
    ring
  exact ⟨(mul_le_mul_of_nonneg_left hp P.amp).trans he,
    (mul_le_mul_of_nonneg_left hq P.amp).trans he⟩

end FoldExit.Carrier
