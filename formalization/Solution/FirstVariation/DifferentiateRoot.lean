module

public import Solution.FirstVariation.GeneralSlope

public section

/-! # Linearized elliptic constraint and slow reaction on the attracting sheet -/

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

lemma root_range (hR : Smoothing.Region ip δ) (hv : RootField ip 0 v) :
    Range p δ ip.R_inc 0 ((graph ip).lower v) v :=
  ⟨hR.cover,by rw [abs_zero]; exact hR.pos.le,hv.graph.le,hv.small.le⟩

lemma differentiate_root (W : Sensitivity.Domain ip B m) (hv : RootField ip 0 v)
    (hh : 0 < (graph ip).height v) (hR : Smoothing.Region ip δ) (w : X) :
    let u := (graph ip).lower v
    let z := fderiv ℝ (graph ip).lower v w
    lap p z (-((columns p 0 u v).top ip.rp.fc.fb.hL z w)) ∧
    fderiv ℝ (reaction ip) v w = (columns p 0 u v).bottom ip.rp.fc.fb.hL z w := by
  let g := graph ip
  let b : ℝ → X := fun t => v + t • w
  have h₀ : b 0 = v := by simp [b]
  have hb : HasDerivAt b w 0 := by
    simpa [b] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
  have hl := ip.rp.fc.fb.hL
  have hd := (root_twice W hv hh).differentiableAt (by norm_num)
  have hu : HasDerivAt (fun t => g.lower (b t)) (fderiv ℝ g.lower v w) 0 := by
    have hc : HasFDerivAt g.lower (fderiv ℝ g.lower v) (b 0) := h₀.symm ▸ hd.hasFDerivAt
    exact hc.comp_hasDerivAt _ hb
  have hs : Range p δ ip.R_inc 0 (g.lower (b 0)) (b 0) := by
    rw [h₀]
    exact root_range hR hv
  obtain ⟨hf,hg⟩ := columns_curve hR hs hu hb
  rw [h₀] at hf hg
  constructor
  · have h₁ := (invQCLM p).hasFDerivAt.comp_hasDerivAt _ hf.neg
    have h₂ := (lapToNeg1 p).hasFDerivAt.comp_hasDerivAt _ hu
    have he : (lapToNeg1 p ∘ (fun t => g.lower (b t))) =ᶠ[𝓝 (0:ℝ)]
        invQCLM p ∘ (fun t => -(FoldExit.F p 0 0 (g.lower (b t)) (b t))) := by
      have ht := hb.continuousAt.tendsto
      rw [h₀] at ht
      filter_upwards [ht.eventually (root_near hv hh)] with t ht'
      exact (invQCLM_of_lap (lower_equilibrium W.chart ht').2).symm
    exact lap_of_negative ((h₁.congr_of_eventuallyEq he).unique h₂)
  · have hr := (slow_twice hl W.chart hv.lower hh).differentiableAt (by norm_num)
    have hc : HasFDerivAt (reaction ip) (fderiv ℝ (reaction ip) v) (b 0) := by
      rw [h₀]
      exact hr.hasFDerivAt
    exact (hc.comp_hasDerivAt _ hb).unique hg

end FoldExit.FirstVariation
