module

public import Solution.Coupling.ColumnErrors

@[expose] public section

/-! # The coupled error bound from two independent integral defects -/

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
variable {H : Columns} {B₁ B₂ : ℝ → X →L[ℝ] X} {hl : 0 < p.L}

def response (hl : 0 < p.L) (r : Run) (ε T a : ℝ) (f g : ℝ → X) : Layer p :=
  layer p (leadingOp hl ε r T) (watchingOp hl ε r T) ε a f g

def sourceCost (hl : 0 < p.L) (k : ℕ) (m : Family) (x y : Input) (ε σ a : ℝ) (f g : ℝ → X) :=
  bill hl k m x y ε σ (concentrate ε a f) (concentrate ε a g)

theorem column_bounds (H : Motion h x y ε T) (hL : 0 ≤ L)
    (hc : ∀ t ∈ Icc 0 T, Controlled p k (dissipation p B.b) L (actual p ε (m.run 0 ε x) t))
    (hf : Continuous f) (hg : Continuous g) (D : Trial p ε T w) (σ a : ℝ) :
    Bounds h x y σ k L (response ip.rp.fc.fb.hL (m.run 0 ε x) ε T a f g) D
      (fun t => sourceCost ip.rp.fc.fb.hL k m x y ε σ a f g t +
        trialCost ip.rp.fc.fb.hL k D (m.run 0 ε x) t) := by
  let hl := ip.rp.fc.fb.hL
  let r := m.run 0 ε x
  let P := response hl r ε T a f g
  obtain ⟨h₁,h₂⟩ := actual_stable H hL hc
  refine ⟨hL,H,sampled_layer h₁ h₂ p ε a T hf hg,
    (bill_majorant H (continuous_concentrate hf ε a)
      (continuous_concentrate hg ε a) k σ).plus (trial_majorant H D k),?_,?_⟩
  · intro t ht
    have hd : P.drive t = (actual p ε r t).first hl (P.flow t) + concentrate ε a f t := by
      change leadingOp hl ε r T t (P.flow t) + _ = _
      rw [leadingOp,clip_eq ht]
    refine ⟨_,(hc t ht).fu,?_⟩
    rw [fast_identity hl D m x y σ P _ t hd]
    refine (fast_cost (hc t ht) hl _ _ _ _).trans (add_le_add le_rfl ?_)
    exact add_le_add (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
  intro t ht
  have hd : P.deposit t = concentrate ε a g t + (actual p ε r t).third hl (P.flow t) := by
    change _ + watchingOp hl ε r T t (P.flow t) = _
    rw [watchingOp,clip_eq ht]
  rw [slow_identity hl D m x y σ P _ t hd]
  refine (slow_cost (hc t ht) hl _ _ _ _).trans (add_le_add le_rfl ?_)
  exact add_le_add (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

end FoldExit.Coupling
