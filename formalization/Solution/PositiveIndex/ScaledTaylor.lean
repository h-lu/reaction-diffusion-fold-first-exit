module

public import Solution.PositiveIndex.ScaledError

public section

/-! # Returning the scaled quadratic error to the nonlinear remainder -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.PositiveIndex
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
variable {Y₁ Y₂ : ℕ → ℝ → ℝ} {ω₀ : ℕ → ℝ}
open FoldExit.Defect
variable {r' : Run}

lemma scaled_taylor (hl : 0 < p.L) (hf : HessianControl φ δ K)
    (hr : Range p δ L ε u v) (hr' : Range p δ L ε u' v')
    (he : 0 ≤ ε) (hm : 1 ≤ M) (hd : d = 1 ∨ d = 2) (hz : onSegment p u v u' v' (Below φ d))
    (hb : Fit p a A C M (u'-u) (v'-v) ξ η)
    (hw : M^d • (2:ℝ) • w = principalPart p φ d ε u v ξ η) :
    M^d * ‖lower p 2 (nonlinear hl φ ε u v u' v' - w)‖ ≤
      4 * price p K (lossFactor d ε M a) A C := by
  have hp := pow_pos (one_pos.trans_le hm) d
  apply (le_div_iff₀' hp).mp
  apply taylor hl hf.smooth hr hr'
  intro s hs
  have hh := hessian_estimate hl hf hr hr' he hm hd hz hb hs
  rw [← hw,← smul_sub,map_smul,norm_smul,Real.norm_of_nonneg hp.le] at hh
  exact (le_div_iff₀' hp).mpr hh

lemma pointwise (P : Snapshot A₀ y ε T d n j α t) (hd : d ≤ 2)
    (hf : HessianControl φ h.R A₀.C)
    (hz : LowerOn p φ d (m.run 0 ε x) (m.run 0 ε y) t) :
    μ p n^d * errorSize ip.rp.fc.fb.hL φ m x y false d n j α ε t ≤
      4 * price p A₀.C (lossFactor d ε (μ p n) (weakMod A₀ n α))
        (departure A₀ y n j α ε T t) (combined A₀ y n j α ε T t) := by
  have hd' : d = 1 ∨ d = 2 := by have := P.index; omega
  have hh := (P.wave.pair P.time).data
  have hm := P.wave.large.full
  have hl := ip.rp.fc.fb.hL
  exact scaled_taylor hl hf hh.start hh.finish P.wave.param.1.le hm hd' hz
    (firm_fit P) (core_eq hl h.W.region hf.smooth hh.start hd' (one_pos.trans_le hm) j α)

end FoldExit.PositiveIndex
