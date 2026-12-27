module

public import Solution.Principal.PureImpulse

@[expose] public section

/-! # The same unprojected nonlinear error for either reaction -/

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

def nonlinear (hl : 0 < p.L) (φ : Reaction) (ε : ℝ) (u v u' v' : X) :=
  react p φ ε u' v' - react p φ ε u v - FirstVariation.rate hl φ ε u v (u'-u) (v'-v)

def raw (hl : 0 < p.L) (φ : Reaction) (m : Family) (x y : Input) (ε t : ℝ) :=
  let r := m.run 0 ε x
  let r' := m.run 0 ε y
  nonlinear hl φ ε (r.u t) (r.v t) (r'.u t) (r'.v t)

lemma actual_f (hl : 0 < p.L) (m : Family) (x y : Input) (ε t : ℝ) :
    remainF hl m x y ε t = raw hl p.f m x y ε t := by
  simp only [remainF,df,drift_u_eq,Injection.du,Injection.dv,errU,errV,proj_zero]
  rfl

lemma actual_g (hl : 0 < p.L) (m : Family) (x y : Input) (ε t : ℝ) :
    remainG hl m x y ε t = QCLM (raw hl p.g m x y ε t) := by
  simp only [remainG,dg,drift_v_eq,Injection.du,Injection.dv,errU,errV,proj_zero]
  rw [raw,nonlinear,map_sub,FirstVariation.rate,map_add,QCLM_eq_Q (_-_)]
  rfl

def errorSize (hl : 0 < p.L) (φ : Reaction) (m : Family) (x y : Input)
    (fast : Bool) (d n j : ℕ) (α ε t : ℝ) :=
  ‖lower p 2 (raw hl φ m x y ε t -
    core p (weight p fast d φ) ε (m.run 0 ε x) fast d n j α t)‖

def approx (hl : 0 < p.L) (φ : Reaction) (m : Family) (x : Input)
    (fast : Bool) (d n j : ℕ) (ε T t : ℝ) :=
  modeled hl (weight p fast d φ) ε (m.run 0 ε x) T (frequency p fast n ε) j t

lemma scalar_error (hl : 0 < p.L) (hh : 1 ≤ p.h) (hn : 0 < n) (ha : 0 < α)
    (he : 0 < ε) (ht : t ∈ Icc 0 T) (hk : 2 ≤ k)
    (hf : ‖react p (weight p fast d φ) ε ((m.run 0 ε x).u t) ((m.run 0 ε x).v t)‖ ≤ A)
    (y : Input) (j : ℕ) :
    let σ := unitChange p fast d p.h n α ε
    ‖lower p k (σ⁻¹ • raw hl φ m x y ε t - approx hl φ m x fast d n j ε T t)‖ ≤
      σ⁻¹ * errorSize hl φ m x y fast d n j α ε t +
      cost p 0*A*spill p n j ε (frequency p fast n ε) t := by
  intro σ
  have hσ : 0 < σ := change_pos hl hn ha he
  let V := core p (weight p fast d φ) ε (m.run 0 ε x) fast d n j α t
  rw [← sub_add_sub_cancel (σ⁻¹ • raw _ _ _ _ _ _ _) (σ⁻¹ • V),map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ (core_estimate hl hh hn ha he ht hk hf fast d j))
  rw [← smul_sub,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hσ)]
  exact mul_le_mul_of_nonneg_left (Correction.lower_antitone p hk _) (inv_pos.mpr hσ).le

end FoldExit.Principal
