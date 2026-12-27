module

public import Solution.RegularArc.ScalarDefect

@[expose] public section

/-! # The remaining scalar forcing vanishes in a regular time band -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.RegularArc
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

def mismatch (ip : IncomingParams p) (m : Family) (x : Input) (e g ξ : ℕ → ℝ)
    (qs : ℕ → Run) (S : ℝ) (i : ℕ) (t : ℝ) :=
  regA m x e g ξ qs i t - frozenA ip m x e g ξ qs S i

lemma frozen_rate (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    Tendsto (fun u : Moment => derivWithin (regA m x e g ξ qs u.1) (Iic u.2) u.2 -
      lowSlope ip (sample p m x S)*mismatch ip m x e g ξ qs S u.1 u.2)
      (regularBand hS.1 e) (𝓝 0) := by
  have hN := band_index hS.1 e (fun i => S/e i)
  have ht : ∀ᶠ u in regularBand hS.1 e, u.2 ∈ Icc (τ/e u.1) (last ip m x e ρ u.1) := by
    filter_upwards [hN.eventually P.path,hN.eventually (P.pre (Ioo_subset_Ico_self hS)),
      band_range hS.1 e (fun i => S/e i)] with u hi hb hu
    exact ⟨hu.1,(hu.2.trans hb.2).trans hi.cut.2⟩
  have hf := error_limit (uT:=Prod.snd) P hS.1 hN (band_time hS.1 (fixed_time P.fine S)) ht
  have hh := hf.1.add (frozen_jet P hS)
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [ht,hN.eventually P.path] with u hu hi
  have hy := (hi.slab.first _ hu).geometry hi.outer.small.1
  obtain ⟨hv,h₁⟩ := reg_point P hS
  have he := low_flux B₀.rates hv h₁ (regV m x e g ξ qs S u.1)
  have hr := split_jet B₀.rates hy.path (regA m x e g ξ qs u.1 u.2)
    (normV m x e g ξ qs u.1 u.2)
  have hs := split_jet B₀.rates (in_domain ip hv.mean hv.small) (regA m x e g ξ qs u.1 u.2)
    (regV m x e g ξ qs S u.1)
  simp only [coord,refArgs,argsAt,lowJet,regA,mismatch,linearError,slopeError,frozenA,
    lowSlope,Span.slopeAt,normalAt,normV,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply]
    at he hr hs ⊢
  rw [hr,hs]
  linear_combination -he

end FoldExit.RegularArc
