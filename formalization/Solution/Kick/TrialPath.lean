module

public import Solution.Kick.ActualMatrix

@[expose] public section

/-! # Linear comparison fields with explicit forcing on the fast time scale -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kick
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

structure Trial (p : Model) (ε T : ℝ) (w : X) where
  ξ : ℝ → X
  η : ℝ → X
  f : ℝ → X
  g : ℝ → X
  fast : mild p 0 1 0 (Icc 0 T) (ξ 0) f ξ
  slow : ∀ t ∈ Icc 0 T, η t = heat p (ε*t) w + advance p ε g t
  contη : ContinuousOn η (Icc 0 T)
  contF : ContinuousOn f (Icc 0 T)
  contG : ContinuousOn g (Icc 0 T)

def Trial.errU (D : Trial p ε T w) (m : Family) (x y : Input) (σ t : ℝ) :=
  σ⁻¹ • Injection.du m x y ε t - D.ξ t

def Trial.errV (D : Trial p ε T w) (m : Family) (x y : Input) (σ t : ℝ) :=
  σ⁻¹ • Injection.dv m x y ε t - D.η t

def Trial.errF (D : Trial p ε T w) (m : Family) (x y : Input) (σ t : ℝ) :=
  σ⁻¹ • df p m x y ε t - D.f t

def Trial.errG (D : Trial p ε T w) (m : Family) (x y : Input) (σ t : ℝ) :=
  σ⁻¹ • (dg p m x y ε t - mainSource p m x y ε t) - D.g t

def Trial.defectF (D : Trial p ε T w) (r : Run) (t : ℝ) :=
  fastLinear p (r.u t) (D.ξ t) (D.η t) - D.f t

def Trial.defectG (D : Trial p ε T w) (r : Run) (t : ℝ) :=
  slowLinear p (r.u t) (r.v t) (D.ξ t) (D.η t) - D.g t

def Trial.defect (D : Trial p ε T w) (r : Run) (t : ℝ) :=
  ‖D.defectF r t‖ + ‖D.defectG r t‖

lemma fast_continuous (hl : 0 < p.L) (h₁ : ContinuousOn U (Icc 0 T))
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g₁ (Icc 0 T)) :
    ContinuousOn (fun t => fastLinear p (U t) (f t) (g₁ t)) (Icc 0 T) := by
  simp only [fastLinear,← mulXCLM_apply p hl]
  fun_prop

lemma slow_continuous (hl : 0 < p.L) (h₁ : ContinuousOn U (Icc 0 T))
    (h₂ : ContinuousOn V (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hg : ContinuousOn g₁ (Icc 0 T)) :
    ContinuousOn (fun t => slowLinear p (U t) (V t) (f t) (g₁ t)) (Icc 0 T) := by
  simp only [slowLinear,← QCLM_eq_Q,← mulXCLM_apply p hl]
  fun_prop

lemma Trial.regular (D : Trial p ε T w) (P : Motion h x y ε T) :
    Majorant T (D.defect (m.run 0 ε x)) := by
  have hl := ip.rp.fc.fb.hL
  obtain ⟨hu,hv⟩ := (h.H.entry 0 x P.base ε P.param).stopped.mild P.live.1
  have h₁ := hu.2.1
  have h₂ := hv.2.1
  have h₃ := D.fast.2.1
  have h₄ := D.contη
  have h₅ := D.contF
  have h₆ := D.contG
  refine ⟨?_,fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)⟩
  exact (((fast_continuous hl h₁ h₃ h₄).sub h₅).norm).add
    (((slow_continuous hl h₁ h₂ h₃ h₄).sub h₆).norm)

end FoldExit.Kick
