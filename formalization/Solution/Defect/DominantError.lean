module

public import Solution.Defect.AbsorbBulk

@[expose] public section

/-! # Transient and uniform terms in the scaled fast response -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Defect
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
open FoldExit.Carrier
variable {H₀ : Coupling.Columns} {ξ₀ η₀ ρ₀ : X} {a₀ c₁ D₁ D₂ : ℝ}

def floorC (A : Damped.Constants h x) (α : ℝ) := gainC h * A.L * A.slowCost α

def stripC (A : Damped.Constants h x) :=
  gainC h * (A.L * pairCost p A.L) + gainC h * pairCost p 1 + transientC A +
    (dissipation p B.b)⁻¹ * (2*pairCost p A.L) + 1

def steadyTerm (A : Damped.Constants h x) (n : ℕ) (α ε : ℝ) :=
  uniformTerm A n α ε + floorC A α * waveAmp p n α / μ p n

def totalTerm (A : Damped.Constants h x) (n j : ℕ) (α ε T t : ℝ) :=
  steadyTerm A n α ε + stripC A * transientError A n j α ε T t

lemma floorC_pos (A : Damped.Constants h x) (ha : 0 ≤ α) : 0 < floorC A α :=
  mul_pos (mul_pos (gainC_pos h) A.lip) (A.slow_pos ha)

lemma stripC_pos (A : Damped.Constants h x) : 0 < stripC A := by
  have h₁ := gainC_pos h
  have h₂ := multiplierC_pos A
  have h₃ := heightC_pos A
  have h₄ := pair_pos p A.lip
  have h₅ := pair_pos p one_pos
  have h₆ := h.W.slope
  have h₇ := A.lip
  unfold stripC transientC
  positivity

lemma steady_nn (A : Damped.Constants h x) (n : ℕ) (ha : 0 ≤ α) (he : 0 ≤ ε) :
    0 ≤ steadyTerm A n α ε := by
  have h₁ := multiplierC_pos A
  have h₂ := floorC_pos A ha
  have h₃ : 0 ≤ waveAmp p n α := height_nn _ _ _ ha
  have h₄ := mu_nonneg p n
  unfold steadyTerm uniformTerm
  positivity

lemma total_major (P : Perturbation h x y ε T false p.h n j α) (A : Damped.Constants h x) :
    Majorant T (totalTerm A n j α ε T) := by
  have hh : Majorant T (fun _ => steadyTerm A n α ε) :=
    ⟨continuousOn_const,fun _ _ => steady_nn A n P.amp P.param.1.le⟩
  exact hh.plus ((transient_major P A).left (stripC_pos A).le)

lemma slow_term (P : Snapshot A₀ y ε T d n j α t) :
    gainC h * (μ p n * (A₀.L * ‖lower p 3 (Injection.dv m x y ε t -
      packet p false n j α ε t)‖)) ≤ floorC A₀ α * waveAmp p n α / μ p n := by
  have hh := P.toPulse.weak P.time
  have hm := one_pos.trans_le P.wave.large.full
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh A₀.lip.le) hm.le) (gainC_pos h).le).trans_eq ?_
  unfold floorC
  field_simp

lemma deviation_bound (P : Snapshot A₀ y ε T d n j α t) (hs : light A₀ n α) :
    let hl := ip.rp.fc.fb.hL
    l2 p (deviation p h.W.slope (fastDiff p m x y n ε) (fastForce p m x y n ε)
      (refField hl m x n j α ε) (refSpeed hl m x n j α ε) t) ≤
        3/4 * diffSize hl m x y n j α ε t + totalTerm A₀ n j α ε T t := by
  intro hl
  have hc := A₀.control P.wave.toMotion t P.time
  have hh := response_cost hl h.W.slope hc n (Injection.du m x y ε t) (Injection.dv m x y ε t)
    (packet p false n j α ε t) (refField hl m x n j α ε t) (df p m x y ε t)
    (refSpeed hl m x n j α ε t)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left P.weak A₀.lip.le)
    (gainC_pos h).le
  have h₂ := mul_le_mul_of_nonneg_left P.gap.2 (gainC_pos h).le
  have h₃ := mul_le_mul_of_nonneg_left P.speed (inv_pos.mpr h.W.slope).le
  refine hh.trans ((add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add le_rfl h₁) (slow_term P)) h₂) (scaled_remainder P hs))
      h₃) P.resolvent).trans_eq ?_)
  unfold diffSize fastDiff totalTerm steadyTerm stripC
  unfold hl
  ring

end FoldExit.Defect
