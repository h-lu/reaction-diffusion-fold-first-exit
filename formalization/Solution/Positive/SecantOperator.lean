module

public import Solution.Positive.LinearPair

@[expose] public section

/-! # A two-point linear operator for the polynomial system -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Positive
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
variable {lam : Option ℝ} {hl : 0 < p.L}
open FoldExit.Relaxation
variable {d₁ d₂ T₀ T₁ d₀ : ℝ} {a₀ b₀ : Input} {r₀ : Run}
  {Y₁ Y₂ F₀ G₀ : ℝ → Input} {A₀ A₁ : ℝ → Input →L[ℝ] Input}

def op (hl : 0 < p.L) (ε : ℝ) (x y : Input) : Input →L[ℝ] Input :=
  let P := ContinuousLinearMap.fst ℝ X X
  let Q₁ := ContinuousLinearMap.snd ℝ X X
  let M := mulXCLM p hl
  ((M (x.1+y.1)).comp P - Q₁).prod
    (ε • QCLM.comp ((M (M x.2 x.2)).comp P + (M (M y.1 (x.2+y.2))).comp Q₁))

lemma op_apply (hl : 0 < p.L) (ε : ℝ) (x y a₀ : Input) :
    op hl ε x y a₀ =
      (mulX p (x.1+y.1) a₀.1 - a₀.2,
      ε • Q (mulX p (mulX p x.2 x.2) a₀.1 + mulX p (mulX p y.1 (x.2+y.2)) a₀.2)) := by
  simp only [op,ContinuousLinearMap.prod_apply,sub_apply,
    ContinuousLinearMap.comp_apply,add_apply,smul_apply,
    QCLM_eq_Q,mulXCLM_apply]
  rfl

lemma op_same (hl : 0 < p.L) (ε : ℝ) (x w : Input) :
    op hl ε x x w = (fastLinear p x.1 w.1 w.2,ε • slowLinear p x.1 x.2 w.1 w.2) := by
  rw [op_apply,← two_smul ℝ,← two_smul ℝ,← mulXCLM_apply p hl x.1 ((2:ℝ) • x.2)]
  simp only [map_smul,mulXCLM_apply,fastLinear,slowLinear]

lemma op_continuous (hl : 0 < p.L) :
    Continuous (fun r : ℝ × Input × Input => op hl r.1 r.2.1 r.2.2) := by
  have hp (A B : Input →L[ℝ] X) :
      A.prod B = (ContinuousLinearMap.inl ℝ X X).comp A +
        (ContinuousLinearMap.inr ℝ X X).comp B := by
    apply ContinuousLinearMap.ext
    intro x
    change (A x,B x) = (A x,(0:X)) + ((0:X),B x)
    simp
  simp only [op,hp]
  fun_prop

def fields (p : Model) (ε : ℝ) (x : Input) : Input :=
  (F p 0 ε x.1 x.2, ε • G p 0 ε x.1 x.2)

lemma secant (hl : 0 < p.L) (hp : quadraticModel p) (ε : ℝ) (x y : Input) :
    fields p ε y - fields p ε x = op hl ε x y (y-x) := by
  rw [op_apply]
  simp only [fields,fast_field hl hp,slow_field hl hp,Prod.mk_sub_mk,Prod.fst_sub,Prod.snd_sub,
    ← smul_sub,add_sub_add_left_eq_sub]
  refine Prod.ext ?_ ?_
  · apply values_ext hl
    intro a _
    simp only [value_subtract hl,value_product hl,value_add hl]
    ring
  · apply congrArg (fun z : X => ε • z)
    rw [← QCLM_eq_Q,← QCLM_eq_Q,← map_sub,QCLM_eq_Q]
    apply congrArg Q
    apply values_ext hl
    intro a _
    simp only [value_subtract hl,value_product hl,value_add hl]
    ring

end FoldExit.Positive
