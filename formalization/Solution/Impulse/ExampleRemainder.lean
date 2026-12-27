module

public import Solution.Impulse.EnergyProduct

@[expose] public section

/-! # Exact expansion for the quadratic fast and cubic slow reactions -/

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

def quadraticModel (p : Model) : Prop :=
  p.H = 0 ∧ p.g = fun (u,v,_) => u*v^2

lemma specific (L : ℝ) (k : ℕ) : quadraticModel (exampleModel L k) := ⟨rfl,rfl⟩

def fastLinear (p : Model) (u ξ η : X) := mulX p ((2:ℝ) • u) ξ - η

def slowLinear (p : Model) (u v ξ η : X) :=
  Q (mulX p (mulX p v v) ξ + mulX p ((2:ℝ) • mulX p u v) η)

def leading (p : Model) (u w : X) := Q (mulX p u (mulX p w w))

def slowRest (p : Model) (u v v' ξ η w : X) :=
  Q (mulX p u (mulX p (η-w) (η+w)) + mulX p (v+v') (mulX p ξ η))

lemma expand_fast (hp : quadraticModel p) (H : Motion h x y ε T) (ht : t ∈ Icc 0 T) :
    df p m x y ε t = fastLinear p ((m.run 0 ε x).u t) (Injection.du m x y ε t) (Injection.dv m x y ε t) +
      mulX p (Injection.du m x y ε t) (Injection.du m x y ε t) := by
  have hl := ip.rp.fc.fb.hL
  have hy := (H.pair ht).data
  unfold df Injection.du Injection.dv
  rw [drift_u_eq,proj_zero]
  apply values_ext hl
  intro s hs
  simp only [fastLinear,errU,errV,proj_zero,value_subtract hl,value_add hl,value_mulX hl _ _ hs,
    value_smul,react_value hl h.W.region.fast hy.finish hs,react_value hl h.W.region.fast hy.start hs,
    Model.f,hp.1,Pi.zero_apply]
  ring

lemma expand_slow (hp : quadraticModel p) (H : Motion h x y ε T) (ht : t ∈ Icc 0 T) (w : X) :
    let r := m.run 0 ε x
    let r' := m.run 0 ε y
    let ξ := Injection.du m x y ε t
    let η := Injection.dv m x y ε t
    dg p m x y ε t = slowLinear p (r.u t) (r.v t) ξ η + leading p (r.u t) w +
      slowRest p (r.u t) (r.v t) (r'.v t) ξ η w := by
  have hl := ip.rp.fc.fb.hL
  have hy := (H.pair ht).data
  dsimp only
  unfold dg Injection.du Injection.dv
  rw [drift_v_eq,proj_zero,slowLinear,leading,slowRest]
  simp only [← QCLM_eq_Q,← map_add]
  congr 1
  apply values_ext hl
  intro s hs
  simp only [errU,errV,proj_zero,value_subtract hl,value_add hl,value_mulX hl _ _ hs,value_smul,
    react_value hl h.W.region.slow hy.finish hs,react_value hl h.W.region.slow hy.start hs]
  rw [hp.2]
  ring

end FoldExit.Impulse
