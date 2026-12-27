module

public import Solution.Damped.SlowInterval

@[expose] public section

/-! # An inverse-frequency bound on the Taylor source in the weak norm -/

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

def Constants.bulkCost (A : Constants h x) (α : ℝ) :=
  cost p 0 * A.C * (1+3*(rough h A.K*α))

lemma Constants.bulk_pos (A : Constants h x) (ha : 0 ≤ α) : 0 < A.bulkCost α := by
  have hc := cost_pos p 0
  have hf := A.fast.pos
  have hr := rough_pos h A.smooth
  unfold bulkCost; positivity

lemma Pulse.force (P : Pulse A₀ y ε T d n j α) (ht : t ∈ Icc 0 T)
    (hf : HessianControl φ h.R A₀.C)
    (hz : LowerOn p φ d (m.run 0 ε x) (m.run 0 ε y) t) :
    ‖Dual.lower p 3 (raw ip.rp.fc.fb.hL φ m x y ε t)‖ ≤
      bulk p A₀.C ε (l2 p (Injection.du m x y ε t)) (shell p m x y ε n α t) := by
  have hh := activity_le (m:=m) (P.wave.budget 0).1 ht
  exact bulk_raw P.wave.toMotion hf ht P.index hz
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hh)
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hh)

lemma Pulse.crude (P : Pulse A₀ y ε T d n j α) (ht : t ∈ Icc 0 T) :
    bulk p A₀.C ε (l2 p (Injection.du m x y ε t)) (shell p m x y ε n α t) ≤
      A₀.bulkCost α / μ p n * shell p m x y ε n α t := by
  have hm := one_pos.trans_le P.wave.large.full
  have he := P.wave.param.1.le
  have h₁ := mul_le_of_le_one_right he ((shell_bound P.wave A₀.smooth ht).trans P.size)
  have h₂ := (le_div_iff₀ hm).mpr P.small
  have h₃ := fast_size P.wave A₀.smooth ht
  have hh := add_le_add (h₁.trans h₂) (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 3))
  unfold bulk
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hh
    (mul_pos (cost_pos p 0) A₀.fast.pos).le).trans_eq ?_) ((shell_major P.wave).nn t ht)
  unfold Constants.bulkCost
  ring

lemma Pulse.bound (P : Pulse A₀ y ε T d n j α) :
    WeakBound h x y ε T A₀.L (fun s => A₀.bulkCost α / μ p n * shell p m x y ε n α s) := by
  have hm := one_pos.trans_le P.wave.large.full
  have hk := A₀.bulk_pos P.wave.amp
  refine ⟨P.wave.toMotion,A₀.lip,(shell_major P.wave).left (div_pos hk hm).le,
    A₀.control P.wave.toMotion,?_,?_⟩
  · intro t ht
    rw [actual_f]
    exact (P.force ht A₀.fast (P.lower t ht).1).trans (P.crude ht)
  intro t ht
  rw [actual_g,QCLM_eq_Q,lower_Q]
  exact (norm_Q_le _).trans ((P.force ht A₀.slow (P.lower t ht).2).trans (P.crude ht))

end FoldExit.Damped
