module

public import Solution.Impulse.WeakRemainder

@[expose] public section

/-! # Pointwise majorants for the two source errors of a slow wave -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Impulse
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}

def freeV (p : Model) (x y : Input) (ε t : ℝ) := heat p (ε*t) (initialV p x y)
def fastError (p : Model) (m : Family) (x y : Input) (ε t : ℝ) :=
  mulX p (Injection.du m x y ε t) (Injection.du m x y ε t)
def slowError (p : Model) (m : Family) (x y : Input) (ε t : ℝ) :=
  slowRest p ((m.run 0 ε x).u t) ((m.run 0 ε x).v t) ((m.run 0 ε y).v t)
    (Injection.du m x y ε t) (Injection.dv m x y ε t) (freeV p x y ε t)

def pointError (p : Model) (m : Family) (x y : Input) (ε t : ℝ) :=
  ‖lower p 2 (fastError p m x y ε t)‖ + ‖lower p 2 (slowError p m x y ε t)‖

lemma energy_controls (P : Perturbation h x y ε T false H n j α) (ht : t ∈ Icc 0 T) :
    let Y := energyEnvelope p m x y ε false H n α t
    ‖lower p 1 (Injection.du m x y ε t)‖ ≤ Y ∧ ‖lower p 1 (Injection.dv m x y ε t)‖ ≤ Y ∧
    ‖lower p 1 (freeV p x y ε t)‖ ≤ Y := by
  have hz := (P.budget 0).1
  have hh := activity_le (m:=m) hz ht
  refine ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hh,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hh,?_⟩
  exact ((le_add_of_nonneg_left (norm_nonneg _)).trans (hz.2 t ht)).trans
    (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)))

lemma point_estimate (P : Perturbation h x y ε T false H n j α) (hK : Gain K)
    (ht : t ∈ Icc 0 T) :
    pointError p m x y ε t ≤ sourceFactor p ip.R_inc *
      (residualCost K (dissipation p B.b) h.L * (height p H n α / Real.sqrt (q p n))) *
      energyEnvelope p m x y ε false H n α t := by
  have h₁ := (P.pair ht).data
  obtain ⟨hx,hy,hw⟩ := energy_controls P ht
  have h₂ := P.energy_error hK ht
  have hz : initialU p x y = 0 := by rw [P.input,(pair_initial h.hh).1]; rfl
  have he : restU p m x y ε t = Injection.du m x y ε t := by
    rw [restU,Injection.residual,hz,← heatCLM_eq_heat p _ (mul_nonneg zero_le_one ht.1),map_zero,sub_zero]
  simp only [Convolution.component,he] at h₂
  exact rest_bound ip.rp.fc.fb.hL h₁.start.fast h₁.start.slow h₁.finish.slow
    ((le_add_of_nonneg_right (norm_nonneg _)).trans h₂)
    ((le_add_of_nonneg_left (norm_nonneg _)).trans h₂) hx hy hw

end FoldExit.Impulse
