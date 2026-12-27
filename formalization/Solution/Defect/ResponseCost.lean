module

public import Solution.Defect.DefectSplit

@[expose] public section

/-! # Energy estimates for each term of the scaled fast equation -/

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

lemma response_cost (hl : 0 < p.L) (hγ : 0 < γ) (hc : Coupling.Controlled p 3 γ L H₀)
    (n : ℕ) (ξ η z w f g : X) :
    let M := μ p n
    let D := 1 + γ⁻¹
    l2 p (dampInv p hγ (M • f + γ • M • ξ - g) - w) ≤
      1/2*l2 p (M • ξ-w) + D*(L*‖lower p 3 w‖) +
      D*(M*(L*‖lower p 3 (η-z)‖)) +
      D*(M*‖lower p 3 (H₀.second hl z - w)‖) +
      D*(M*‖lower p 3 (f-H₀.top hl ξ η)‖) +
      γ⁻¹*l2 p g + ‖Carrier.discrepancy p hγ n w‖ := by
  intro M D
  rw [split hl hγ H₀ M ξ η z w f g]
  have hm := mu_nonneg p n
  have hv := (scaled_force hγ hm (H₀.second hl (η-z))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (product_estimate hl hc.fv (η-z)) hm) (by positivity))
  exact (lower_seven _ _ _ _ _ _ _ _).trans
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (small_feedback hl hγ hc _) (weak_feedback hl hγ hc _)) hv)
      (scaled_force hγ hm _)) (scaled_force hγ hm _)) (dampInv_energy _ hγ _)) le_rfl)

def fastDiff (p : Model) (m : Family) (x y : Input) (n : ℕ) (ε t : ℝ) :=
  μ p n • Injection.du m x y ε t

def fastForce (p : Model) (m : Family) (x y : Input) (n : ℕ) (ε t : ℝ) :=
  μ p n • df p m x y ε t

def diffSize (hl : 0 < p.L) (m : Family) (x y : Input) (n j : ℕ) (α ε t : ℝ) :=
  l2 p (fastDiff p m x y n ε t - refField hl m x n j α ε t)

lemma diff_major (P : Motion h x y ε T) (n j : ℕ) (α : ℝ) :
    Majorant T (diffSize ip.rp.fc.fb.hL m x y n j α ε) :=
  majorant_norm ((((Regularize.actual_mild P).1.2.1).const_smul (μ p n)).sub
    (signal_cont ip.rp.fc.fb.hL (settled p m x) n j α ε).continuousOn) p 1

lemma fast_upper (hl : 0 < p.L) (m : Family) (x y : Input) (n j : ℕ) (α ε t : ℝ) :
    μ p n * l2 p (Injection.du m x y ε t) ≤ diffSize hl m x y n j α ε t +
      l2 p (refField hl m x n j α ε t) := by
  rw [diffSize,fastDiff,l2,l2,l2,map_sub,map_smul]
  exact (norm_le_norm_sub_add (μ p n • lower p 1 (Injection.du m x y ε t)) _).trans'
    (by rw [norm_smul,Real.norm_of_nonneg (mu_nonneg p n)])

end FoldExit.Defect
