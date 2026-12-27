module

public import Solution.Damped.DampedComparison

@[expose] public section

/-! # Weak control of both sources after subtraction of the background columns -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Damped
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
open FoldExit.Expansion

structure WeakBound (h : Setup ip B m E b θ I) (x y : Input) (ε T L : ℝ) (R : ℝ → ℝ) : Prop where
  live : Motion h x y ε T
  lip : 0 < L
  regular : Majorant T R
  columns : ∀ t ∈ Icc 0 T, Coupling.Controlled p 3 (dissipation p B.b) L (Coupling.actual p ε (m.run 0 ε x) t)
  fast : ∀ t ∈ Icc 0 T, ‖lower p 3 (remainF ip.rp.fc.fb.hL m x y ε t)‖ ≤ R t
  slow : ∀ t ∈ Icc 0 T, ‖lower p 3 (remainG ip.rp.fc.fb.hL m x y ε t)‖ ≤ R t

lemma WeakBound.driven (H : WeakBound h x y ε T L R) :
    Driven p 3 (dissipation p B.b) L T (initialU p x y)
      (Injection.du m x y ε) (df p m x y ε)
      (fun t => L * Convolution.component p 3 (Injection.dv m x y ε) t + R t) := by
  obtain ⟨hu,hv⟩ := Regularize.actual_mild H.live
  have hl := ip.rp.fc.fb.hL
  refine ⟨hl,h.W.slope,H.lip.le,H.live.time,hu,H.live.free.2.2,
    ((majorant_norm hv.2.1 p 3).left H.lip.le).plus H.regular,?_⟩
  intro t ht
  have hc := H.columns t ht
  refine ⟨_,hc.fu,?_⟩
  have he := fast_cost hc hl (Injection.du m x y ε t) (Injection.dv m x y ε t)
    (remainF hl m x y ε t) 0
  simp only [add_zero,remainF,add_sub_cancel,map_zero,norm_zero] at he
  exact he.trans (add_le_add le_rfl (H.fast t ht))

lemma WeakBound.advance (H : WeakBound h x y ε T L R) (ht : t ∈ Icc 0 T) :
    ‖lower p 3 (Deep.advance p ε (dg p m x y ε) t)‖ ≤
      L * sizeSum p 3 ε T (Injection.du m x y ε) (Injection.dv m x y ε) + mass ε T R := by
  obtain ⟨hu,hv⟩ := Regularize.actual_mild H.live
  have hu' := majorant_norm hu.2.1 p 3
  have hv' := majorant_norm hv.2.1 p 3
  have hz := (hu'.plus hv').left H.lip.le
  refine (advance_le H.live.param.1.le ht (slow_source_cont H.live)
    (hz.plus H.regular) ?_).trans_eq ?_
  · intro s hs
    have ht' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    have hl := ip.rp.fc.fb.hL
    have he := slow_cost (H.columns s ht') hl (Injection.du m x y ε s) (Injection.dv m x y ε s)
      (remainG hl m x y ε s) 0
    simp only [add_zero,remainG,add_sub_cancel,map_zero,norm_zero] at he
    exact he.trans (add_le_add le_rfl (H.slow s ht'))
  rw [mass_add _ H.live.time hz H.regular,mass_left,mass_add _ H.live.time hu' hv']
  rfl

end FoldExit.Damped
