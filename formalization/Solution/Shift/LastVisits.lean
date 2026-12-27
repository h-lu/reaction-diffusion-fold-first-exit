module

public import Solution.RegularArc.RegularLimit

@[expose] public section

/-! # The reference orbit approaches the terminal reduced graph -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Shift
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
open FoldExit.Phase
variable {hS : S ∈ Ioo τ (contact p 0 m x).T}
open FoldExit.RegularArc

abbrev tailBand (ip : IncomingParams p) (m : Family) (x : Input) (e : ℕ → ℝ) (ρ : ℝ)
    (ht : τ < (contact p 0 m x).T) :=
  band ht e (last ip m x e ρ)

lemma last_visits (P : Travel d x τ ρ A M K e g ξ qs) :
    ∀ᶠ u : Moment in tailBand ip m x e ρ P.time.2,
      Visit h a (e u.1) (reference m x e u.1) u.2 ∧ ReadyAt B₀ (e u.1) := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr P.time.2
  have hN := band_index P.time.2 e (last ip m x e ρ)
  filter_upwards [band_interval P.time.2 ht e (last ip m x e ρ),
    hN.eventually P.live,hN.eventually (P.fine.eps.eventually B₀.eventually)] with u hu hi he
  exact ⟨hi.first _ ⟨(div_le_div_of_nonneg_right ht.1.le hu.1.le).trans hu.2.1,hu.2.2⟩,he⟩

lemma last_fields (P : Travel d x τ ρ A M K e g ξ qs) (J : Upper.Context h) :
    Tendsto (fun u : Moment => joinedInput (e u.1) (reference m x e u.1) u.2)
      (tailBand ip m x e ρ P.time.2)
      (𝓝 ((0:ℝ),(chart ip).lower (contact p 0 m x).v,(contact p 0 m x).v)) := by
  let z := contact p 0 m x
  have hv : RootField ip 0 z.v :=
    (input_red h.H 0 P.base).field _ (right_mem_Icc.mpr (P.time.1.trans P.time.2).le)
  have he := (P.fine.eps.mono_right nhdsWithin_le_nhds).comp
    (band_index P.time.2 e (last ip m x e ρ))
  have ht := terminal_args P J
  have hu := (surface_strict B₀ hv).continuousAt.tendsto.comp ht
  have h₁ := he.const_mul B₀.Y
  rw [mul_zero] at h₁
  have hr : Tendsto (fun y : Moment =>
      Transport.residual ip ((reference m x e y.1).u y.2) ((reference m x e y.1).v y.2))
      (tailBand ip m x e ρ P.time.2) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _)
      ((last_visits P).mono fun _ hi => (hi.1.geometry hi.2).size) h₁)
  have h₂ := hr.add hu
  rw [zero_add] at h₂
  refine he.prodMk_nhds ((h₂.congr' ?_).prodMk_nhds ht.snd_nhds)
  exact Eventually.of_forall fun _ => sub_add_cancel _ _

lemma last_reaction (P : Travel d x τ ρ A M K e g ξ qs) (J : Upper.Context h) :
    Tendsto (fun y : Moment => jointSlow p 0 (joinedInput (e y.1) (reference m x e y.1) y.2))
      (tailBand ip m x e ρ P.time.2) (𝓝 (reaction ip (contact p 0 m x).v)) := by
  have hv : RootField ip 0 (contact p 0 m x).v :=
    (input_red h.H 0 P.base).field _ (right_mem_Icc.mpr (P.time.1.trans P.time.2).le)
  exact (slow_strict J.op hv.graph hv.small).continuousAt.tendsto.comp (last_fields P J)

end FoldExit.Shift
