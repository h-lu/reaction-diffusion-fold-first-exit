module

public import Solution.Coupling.Implication

@[expose] public section

/-! # Four multiplication operators in the actual linearization -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Coupling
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
variable {P : Layer p} {layers : ℕ → Layer p} {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}

structure Columns where
  fu : X
  fv : X
  gu : X
  gv : X

def columns (p : Model) (ε : ℝ) (u v : X) : Columns :=
  ⟨react p (dx p.f) ε u v,react p (dy p.f) ε u v,
    react p (dx p.g) ε u v,react p (dy p.g) ε u v⟩

def actual (p : Model) (ε : ℝ) (r : Run) (t : ℝ) :=
  columns p ε (r.u t) (r.v t)

def Columns.first (H : Columns) (hl : 0 < p.L) := mulXCLM p hl H.fu
def Columns.second (H : Columns) (hl : 0 < p.L) := mulXCLM p hl H.fv
def Columns.third (H : Columns) (hl : 0 < p.L) := QCLM.comp (mulXCLM p hl H.gu)
def Columns.fourth (H : Columns) (hl : 0 < p.L) := QCLM.comp (mulXCLM p hl H.gv)

def Columns.top (H : Columns) (hl : 0 < p.L) (u v : X) :=
  H.first hl u + H.second hl v

def Columns.bottom (H : Columns) (hl : 0 < p.L) (u v : X) :=
  H.third hl u + H.fourth hl v

structure Controlled (p : Model) (k : ℕ) (γ L : ℝ) (H : Columns) : Prop where
  fu : admissibleFactor p k γ L (H.fu - flat (-γ))
  fv : controls p k H.fv L
  gu : controls p k H.gu L
  gv : controls p k H.gv L

variable {H : Columns}

lemma subtract_flat (hl : 0 < p.L) (H : Columns) (γ : ℝ) (u : X) :
    H.first hl u - (-γ) • u = mulX p (H.fu - flat (-γ)) u := by
  rw [← mulXCLM_apply p hl (_ - _) u,map_sub,sub_apply,
    mulXCLM_apply p hl (flat _),mulX_flat p hl]
  rfl

lemma product_estimate (hl : 0 < p.L) (hh : controls p k w L) (u : X) :
    ‖lower p k (mulXCLM p hl w u)‖ ≤ L * ‖lower p k u‖ := by
  rw [mulXCLM_apply,Dual.mul_eq hl]
  exact hh.apply hl (by omega) _

lemma Controlled.negative (hh : Controlled p k γ L H) (hl : 0 < p.L) (u : X) :
    ‖H.first hl u - (-γ) • u‖ ≤ γ/2 * ‖u‖ := by
  rw [subtract_flat,← mulXCLM_apply p hl]
  simpa only [lower_zero] using product_estimate hl hh.fu.1 u

lemma Controlled.observe (hh : Controlled p k γ L H) (hl : 0 < p.L) (u : X) :
    ‖H.third hl u‖ ≤ L * ‖u‖ := by
  rw [Columns.third,ContinuousLinearMap.comp_apply,QCLM_eq_Q]
  refine (norm_Q_le _).trans ?_
  rw [mulXCLM_apply,Dual.mul_eq hl]
  simpa only [lower_zero] using hh.gu.apply hl (Nat.zero_le _) u

lemma Controlled.slow (hh : Controlled p k γ L H) (hl : 0 < p.L) (u v : X) :
    ‖lower p k (H.bottom hl u v)‖ ≤ L * (‖lower p k u‖ + ‖lower p k v‖) := by
  simp only [Columns.bottom,Columns.third,Columns.fourth,ContinuousLinearMap.comp_apply,QCLM_eq_Q]
  rw [map_add,lower_Q,lower_Q,mul_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_Q_le _).trans (product_estimate hl hh.gu u))
    ((norm_Q_le _).trans (product_estimate hl hh.gv v)))

end FoldExit.Coupling
