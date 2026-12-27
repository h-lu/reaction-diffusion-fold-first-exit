module

public import Solution.Relaxation.DefectCriterion

@[expose] public section

/-! # A compact segment of a reduced variation with the corresponding elliptic field -/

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

structure Reference (p : Model) (τ : ℝ) (w : X) where
  u : ℝ → X
  v : ℝ → X
  ξ : ℝ → X
  η : ℝ → X
  f : ℝ → X
  g : ℝ → X
  time : 0 < τ
  contξ : ContinuousOn ξ (Icc 0 τ)
  contF : ContinuousOn f (Icc 0 τ)
  contG : ContinuousOn g (Icc 0 τ)
  fast : ∀ s ∈ Icc 0 τ, lap p (ξ s) (-(f s))
  slow : mild p 0 1 0 (Icc 0 τ) w g η
  fields : ∀ s ∈ Icc 0 τ, f s = fastLinear p (u s) (ξ s) (η s) ∧
    g s = slowLinear p (u s) (v s) (ξ s) (η s)

def tangent (hv : Member W v) (L₀ : Linearized W v)
    (hp : quadraticModel p) (ht : τ ∈ Ioo 0 (orbit m v).T) (w : X) : Reference p τ w := by
  let V := (orbit m v).path
  let U := fun t => (graph ip).lower (V t)
  let Z := L₀.path w
  let A := fun t => fderiv ℝ (graph ip).lower (V t)
  let Y := fun t => A t (Z t)
  have h₁ : Icc 0 τ ⊆ Ico 0 (orbit m v).T := Icc_subset_Ico_right ht.2
  have h₂ := h₁.trans Ico_subset_Icc_self
  have hx : ContinuousOn U (Icc 0 τ) := (hv.window.lower_cont W.chart).mono h₂
  have hy : ContinuousOn V (Icc 0 τ) := hv.equation.2.1.mono h₂
  have hZ := mild_mono (L₀.solution w) h₁
  have hA : ContinuousOn A (Icc 0 τ) := by
    intro t ht'
    have hc := root_twice W (hv.window.field t (h₂ ht')) (hv.red.2.2.2.2.1 t (h₁ ht'))
    exact (hc.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuousAt
      |>.comp_continuousWithinAt (hy t ht')
  have hY : ContinuousOn Y (Icc 0 τ) := hA.clm_apply hZ.2.1
  have hb (s : ℝ) (hs : s ∈ Icc 0 τ) := tangent_equations W
    (hv.window.field s (h₂ hs)) (hv.red.2.2.2.2.1 s (h₁ hs)) hp (Z s)
  exact ⟨U,V,Y,Z,fun s => fastLinear p (U s) (Y s) (Z s),
    fun s => coefficient ip (orbit m v) s (Z s),ht.1,hY,
    fast_continuous ip.rp.fc.fb.hL hx hY hZ.2.1,
    (L₀.coeff.cont.mono h₁).clm_apply hZ.2.1,fun s hs => (hb s hs).1,hZ,
    fun s hs => ⟨rfl,(hb s hs).2⟩⟩

def Reference.drive (R : Reference p τ w) (s : ℝ) := R.ξ s + R.f s

structure Generated (R : Reference p τ w) (D : Trial p ε (τ/ε) w) : Prop where
  tracks : Follows p ε τ R.drive D.ξ
  fast : D.f = relaxSource ε R.drive D.ξ
  path : ∀ t, D.η t = R.η (ε*t)
  slow : ∀ t, D.g t = R.g (ε*t)

theorem Reference.generate (R : Reference p τ w) (e : ℕ → ℝ) :
    ∃ tr : ∀ i, Trial p (e i) (τ/e i) w, ∀ i, 0 < e i → Generated R (tr i) := by
  refine extend_trials p w R.time e (fun _ D => Generated R D) ?_
  intro i hi
  have hd : ContinuousOn R.drive (Icc 0 τ) := R.contξ.add R.contF
  obtain ⟨U,hU⟩ := follows_exists p hi R.time hd
  have hu := hU.path
  rw [← hU.path.1] at hu
  exact ⟨⟨U,fun t => R.η (e i*t),relaxSource (e i) R.drive U,fun t => R.g (e i*t),
    hu,fun _ => slow_scale hi R.slow,scale_cont hi R.slow.2.1,hU.source,
    scale_cont hi R.contG⟩,hU,rfl,fun _ => rfl,fun _ => rfl⟩

end FoldExit.Relaxation
