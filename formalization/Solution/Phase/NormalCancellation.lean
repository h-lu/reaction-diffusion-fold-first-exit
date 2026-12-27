module

public import Solution.Phase.ArgumentBands

public section

/-! # The tangent plane of the stopped reduced variation annihilates the mean forcing -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Phase
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}

lemma reduced_domain (h : Setup ip B m E b θ I) (hx : x ∈ ball p B)
    (hS : S ∈ Icc 0 (contact p 0 m x).T) :
    reducedArgs ip (contact p 0 m x) S ∈ Inner.domain ip.rp.fc.fb.gp := by
  have hv := (input_red h.H 0 hx).path _ hS
  exact in_domain ip ((hv.2.trans (half_lt_self h.D.hR)).trans_le h.D.hinc)
    (hv.1.trans_le h.D.hinc)

lemma flux_diff (j : VelocityBounds ip.rp.fc C)
    (hy : y₀ ∈ Inner.domain ip.rp.fc.fb.gp) : DifferentiableAt ℝ (flux ip) y₀ :=
  (j.chart 0 _ hy).diff (by decide)

lemma flux_cont (j : VelocityBounds ip.rp.fc C) (hy : y₀ ∈ Inner.domain ip.rp.fc.fb.gp) :
    ContinuousAt (fderiv ℝ (flux ip)) y₀ := by
  have hh : ContDiffAt ℝ 4 (flux ip) y₀ := (j.chart 0 _ hy).smooth
  exact (hh.fderiv_right (by norm_num : (2:WithTop ℕ∞)+1 ≤ 4)).continuousAt

lemma flux_slow (j : VelocityBounds ip.rp.fc C)
    (hy : y₀ ∈ Inner.domain ip.rp.fc.fb.gp) (v : X) :
    fderiv ℝ (flux ip) y₀ (0,v) =
      fderiv ℝ (speed p 0 (chart ip) y₀.1) y₀.2 v := by
  obtain ⟨a,u⟩ := y₀
  have hh := (flux_diff j hy).hasFDerivAt.comp (g:=flux ip) (f:=fun v : X => (a,v))
    u ((hasFDerivAt_const a _).prodMk (hasFDerivAt_id _))
  change _ = fderiv ℝ (flux ip ∘ fun v : X => (a,v)) u v
  rw [hh.fderiv]
  simp

lemma annihilate (hv : Member W w) (P : Linearized W w) (u : X) :
    Av p 0 (chart ip) (orbit m w) (fieldD P u) = 0 := by
  let z := orbit m w
  let y := fieldD P u
  have hi := nu_eq_mul_height_deriv ip.rp.fc 0 {z with V := y}
    hv.lower_terminal.1 hv.red.2.2.2.2.2.1 (proj_zero _)
  change Av p 0 (chart ip) z y = (-Av p 0 (chart ip) z (flat 1)) *
    (-Sensitivity.normal ip z y) at hi
  rw [hv.tangent_plane P u,neg_zero,mul_zero] at hi
  exact hi

lemma eval_limit {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ι → E →L[ℝ] F} {g : ι → E} {L : E →L[ℝ] F} {x : E}
    (hf : Tendsto f l (𝓝 L)) (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => f i (g i)) l (𝓝 (L x)) := by
  have hc : Continuous (fun z : (E →L[ℝ] F) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto _).comp (hf.prodMk_nhds hg)

lemma terminal_cancel (P : Travel d x τ ρ A M K e g ξ qs) (J : Upper.Context h)
    (hv : Av p 0 (chart ip) (contact p 0 m x) v = 0)
    (hV : FinalControl (contact p 0 m x).T τ e (last ip m x e ρ) (normV m x e g ξ qs) v) :
    Tendsto (fun u : Moment => normalAt ip (reference m x e u.1) u.2
      (normV m x e g ξ qs u.1 u.2)) (band P.time.2 e (last ip m x e ρ)) (𝓝 0) := by
  have hi := reduced_domain h P.base (right_mem_Icc.mpr (P.time.1.trans P.time.2).le)
  have hf := (flux_cont B₀.rates hi).tendsto.comp (terminal_args P J)
  have hr := (terminal_iff P.time.2 P.fine.positive).mp hV
  have hg := eval_limit hf ((tendsto_const_nhds (x:=(0:ℝ))).prodMk_nhds hr)
  rw [flux_slow B₀.rates hi,at_fold h P.base] at hg
  exact hg.mono_right (le_of_eq (congrArg nhds hv))

end FoldExit.Phase
