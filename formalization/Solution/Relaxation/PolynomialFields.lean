module

public import Solution.Relaxation.SlowScale

public section

/-! # Exact reaction fields and their directional derivatives for the example -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Relaxation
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
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}
variable {seqU : ℕ → ℝ → X}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m}

lemma value_product (hl : 0 < p.L) (u v : X) (a : ℝ) :
    value p (mulX p u v) a = value p u a * value p v a := by
  rw [Dual.mul_eq hl,value_specMul hl]

lemma bundle_value (hl : 0 < p.L) (w : X) : bundle (analysis p (value p w)) = w := by
  have he : analysis p (value p w) = (w : ℕ → ℝ) := funext (analysis_value_eq hl w)
  rw [he]
  ext j
  exact bundle_apply_of_mem w.property j

lemma fast_field (hl : 0 < p.L) (hp : quadraticModel p) (ε : ℝ) (u v : X) :
    F p 0 ε u v = mulX p u u - v := by
  have h : pointwise p p.f ε u v = analysis p (value p (mulX p u u-v)) := by
    unfold pointwise
    congr 1
    funext x
    rw [Model.f,hp.1,Pi.zero_apply,add_zero,value_subtract hl,value_product hl,sq]
  rw [F,proj_zero,h,bundle_value hl]

lemma slow_field (hl : 0 < p.L) (hp : quadraticModel p) (ε : ℝ) (u v : X) :
    G p 0 ε u v = flat (-1) + Q (mulX p u (mulX p v v)) := by
  have h : pointwise p p.g ε u v = analysis p (value p (mulX p u (mulX p v v))) := by
    unfold pointwise
    congr 1
    funext x
    rw [hp.2,value_product hl,value_product hl]
    simp only [sq]
  rw [G,proj_zero,h,bundle_value hl]

lemma product_curve (hl : 0 < p.L) (hu : HasDerivAt U u t) (hv : HasDerivAt V v t) :
    HasDerivAt (fun s => mulX p (U s) (V s)) (mulX p u (V t) + mulX p (U t) v) t := by
  have h := ((mulXCLM p hl).hasFDerivAt.comp_hasDerivAt t hu).clm_apply hv
  simp only [Function.comp_apply,mulXCLM_apply] at h
  exact h.congr_deriv (by abel)

lemma fast_curve (hl : 0 < p.L) (hp : quadraticModel p) (ε : ℝ)
    (hu : HasDerivAt U u t) (hv : HasDerivAt V v t) :
    HasDerivAt (fun s => F p 0 ε (U s) (V s)) (fastLinear p (U t) u v) t := by
  simp only [fast_field hl hp]
  refine ((product_curve hl hu hu).sub hv).congr_deriv ?_
  apply values_ext hl
  intro a _
  simp only [fastLinear,value_subtract hl,value_add hl,value_product hl,value_smul]
  ring

lemma slow_curve (hl : 0 < p.L) (hp : quadraticModel p) (ε : ℝ)
    (hu : HasDerivAt U u t) (hv : HasDerivAt V v t) :
    HasDerivAt (fun s => G p 0 ε (U s) (V s)) (slowLinear p (U t) (V t) u v) t := by
  have h := (QCLM.hasFDerivAt.comp_hasDerivAt t (product_curve hl hu (product_curve hl hv hv))).const_add
    (flat (-1))
  simp only [Function.comp_apply,QCLM_eq_Q] at h
  simp only [slow_field hl hp]
  refine h.congr_deriv ?_
  unfold slowLinear
  apply congrArg Q
  apply values_ext hl
  intro a _
  simp only [value_add hl,value_product hl,value_smul]
  ring

end FoldExit.Relaxation
