module

public import Solution.Expansion.TripleChange

@[expose] public section

/-! # Weak stability of the second-order remainder under a change of both directions -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Expansion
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

lemma quadratic_change (hl : 0 < p.L) (hf : HessianControl φ δ K)
    (hr : Range p δ L ε u v) (hr' : Range p δ L ε u' v')
    (hb : PairFit p a A C (u'-u) (v'-v) ξ η) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖lower p 2 (quadratic p φ ε (Tails.mix u u' s) (Tails.mix v v' s) (u'-u) (v'-v) -
      quadratic p φ ε u v ξ η)‖ ≤ 4 * price p K a A C := by
  have hc {ψ : Reaction} (hh : Control ψ δ K) := hh.field hl hr
  have hd {ψ : Reaction} (hh : Control ψ δ K) :=
    hh.shift hl hr hr' hb.smallU hb.smallV hb.nn hs
  apply mixed_total
  · exact change_triple hl hf.pos.le hb.nn (hc hf.vv) (hd hf.vv)
      hb.sizeV hb.sizeV hb.refV hb.errV hb.errV
  · exact change_triple hl hf.pos.le hb.nn (hc hf.uv) (hd hf.uv)
      hb.sizeU hb.sizeV hb.refU hb.errU hb.errV
  exact change_triple hl hf.pos.le hb.nn (hc hf.uu) (hd hf.uu)
    hb.sizeU hb.sizeU hb.refU hb.errU hb.errU

lemma model_error (hl : 0 < p.L) (hf : HessianControl φ δ K)
    (hr : Range p δ L ε u v) (hr' : Range p δ L ε u' v')
    (hb : PairFit p a A C (u'-u) (v'-v) ξ η) (hw : (2:ℝ) • w = quadratic p φ ε u v ξ η) :
    ‖lower p 2 (nonlinear hl φ ε u v u' v' - w)‖ ≤ 4 * price p K a A C := by
  apply taylor hl hf.smooth hr hr'
  intro s hs
  rw [hw]
  exact quadratic_change hl hf hr hr' hb hs

def freeU (p : Model) (fast : Bool) (n j : ℕ) (α ε t : ℝ) :=
  if fast then packet p fast n j α ε t else 0
def freeV (p : Model) (fast : Bool) (n j : ℕ) (α ε t : ℝ) :=
  if fast then 0 else packet p fast n j α ε t

lemma single (hl : 0 < p.L) (hd : fast = true ∨ d = 0) (r : Run)
    (φ : Reaction) (n j : ℕ) (α ε t : ℝ) :
    (2:ℝ) • core p (weight p fast d φ) ε r fast d n j α t =
      quadratic p φ ε (r.u t) (r.v t) (freeU p fast n j α ε t) (freeV p fast n j α ε t) := by
  have hz (u : X) : mulX p u 0 = 0 := by rw [← mulXCLM_apply p hl,map_zero]
  have hz' (u : X) : mulX p 0 u = 0 := by rw [mulX_comm p,hz]
  rcases hd with (rfl|rfl)
  · have he : weight p true d φ = hessian 2 φ := rfl
    simp [he,core,quadratic,freeU,freeV,discount,triple,hz,smul_smul]
  cases fast
  · have he : weight p false 0 φ = hessian 0 φ := by funext z; simp [Principal.weight]
    simp [he,core,quadratic,freeU,freeV,discount,triple,hz,hz',smul_smul]
  have he : weight p true 0 φ = hessian 2 φ := rfl
  simp [he,core,quadratic,freeU,freeV,discount,triple,hz,smul_smul]

end FoldExit.Expansion
