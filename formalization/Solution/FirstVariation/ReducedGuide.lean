module

public import Solution.FirstVariation.DifferentiateRoot

@[expose] public section

/-! # The elliptic lift of the reduced variation along a compact trajectory -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.FirstVariation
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
open FoldExit.Coupling FoldExit.Relaxation FoldExit.Recovery FoldExit.Regularize
variable {φ : Reaction} {ξ η : X}

lemma rate_cont (hl : 0 < p.L) (hf : regularOn φ δ)
    (hr : ∀ t ∈ Icc 0 τ, Range p δ C ε (U t) (V t))
    (hu : ContinuousOn U (Icc 0 τ)) (hv : ContinuousOn V (Icc 0 τ))
    (hξ : ContinuousOn f (Icc 0 τ)) (hη : ContinuousOn g (Icc 0 τ)) :
    ContinuousOn (fun t => rate hl φ ε (U t) (V t) (f t) (g t)) (Icc 0 τ) := by
  have ha (z : State) :
      ContinuousOn (fun t => react p (partialR φ z) ε (U t) (V t)) (Icc 0 τ) :=
    fun t ht => react_tendsto hl (hf.partial z) (hr t ht)
      tendsto_const_nhds (hu t ht) (hv t ht)
  have hm := (mulXCLM p hl).continuous
  exact ((hm.comp_continuousOn (ha (1,0,0))).clm_apply hξ).add
    ((hm.comp_continuousOn (ha (0,1,0))).clm_apply hη)

structure Guide (L₀ : Linearized W v) (τ : ℝ) (w : X) where
  ξ : ℝ → X
  f : ℝ → X
  g : ℝ → X
  time : 0 < τ
  contξ : ContinuousOn ξ (Icc 0 τ)
  contF : ContinuousOn f (Icc 0 τ)
  contG : ContinuousOn g (Icc 0 τ)
  fast : ∀ s ∈ Icc 0 τ, lap p (ξ s) (-(f s))
  slow : mild p 0 1 0 (Icc 0 τ) w g (L₀.path w)
  fields : ∀ s ∈ Icc 0 τ, let y := (orbit m v).path s
    let H := columns p 0 ((graph ip).lower y) y
    f s = H.top ip.rp.fc.fb.hL (ξ s) (L₀.path w s) ∧
      g s = H.bottom ip.rp.fc.fb.hL (ξ s) (L₀.path w s)

def guide (hv : Member W v) (L₀ : Linearized W v) (hR : Smoothing.Region ip δ)
    (ht : τ ∈ Ioo 0 (orbit m v).T) (w : X) : Guide L₀ τ w := by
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
  have hb (s : ℝ) (hs : s ∈ Icc 0 τ) := differentiate_root W
    (hv.window.field s (h₂ hs)) (hv.red.2.2.2.2.1 s (h₁ hs)) hR (Z s)
  have hr (s : ℝ) (hs : s ∈ Icc 0 τ) := root_range hR (hv.window.field s (h₂ hs))
  exact ⟨Y,fun s => (columns p 0 (U s) (V s)).top ip.rp.fc.fb.hL (Y s) (Z s),
    fun s => coefficient ip (orbit m v) s (Z s),ht.1,hY,
    rate_cont ip.rp.fc.fb.hL hR.fast hr hx hy hY hZ.2.1,
    (L₀.coeff.cont.mono h₁).clm_apply hZ.2.1,fun s hs => (hb s hs).1,hZ,
    fun s hs => ⟨rfl,(hb s hs).2⟩⟩

end FoldExit.FirstVariation
