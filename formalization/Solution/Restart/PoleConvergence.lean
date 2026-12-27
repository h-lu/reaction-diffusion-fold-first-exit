module

public import Solution.Restart.VelocityConvergence

public section

/-! # Continuity of the delay along solutions with a small jump -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Restart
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
variable {ρ' τ' : ℝ} {R₁ : Linearized W (down p x.2)}
variable {ys : ℕ → Input}
open FoldExit.Shift

lemma contact_kappa (P : Seed h x ys τ e g v) (hw : B.δ < W.radius) :
    Tendsto (fun i => κ p 0 (chart ip) (contact p 0 m (ys i)))
      atTop (𝓝 (κ p 0 (chart ip) (contact p 0 m x))) := by
  have hx := (tangents h 0 P.base).domain
  obtain ⟨C,_,hb⟩ := (extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp).vary_step.vary_step
  have hc := (hb 0 _ (domain_hist hx)).smooth.continuousAt
  have ht := (hc.tendsto.comp (contact_locus P hw)).div_const 2
  rw [(velocity_variations hx).1]
  exact ht.congr' (P.live.mono fun i hi =>
    (velocity_variations (tangents h 0 hi.1).domain).1.symm)

lemma contact_nu (P : Seed h x ys τ e g v) (hw : B.δ < W.radius) :
    Tendsto (fun i => ν p 0 (chart ip) (contact p 0 m (ys i)))
      atTop (𝓝 (ν p 0 (chart ip) (contact p 0 m x))) := by
  have hx := (tangents h 0 P.base).domain
  obtain ⟨C,_,hb⟩ := extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  have hc := ((hb 0 _ (domain_hist hx)).smooth.fderiv_right
    (by norm_num : (2:WithTop ℕ∞)+1 ≤ 4)).continuousAt
  have ht := eval_limit (hc.tendsto.comp (contact_locus P hw))
    ((tendsto_const_nhds (x:=(0:ℝ))).prodMk_nhds (contact_velocity P hw))
  unfold ν
  rw [velocity_direction hx]
  exact ht.congr' (P.live.mono fun i hi =>
    (velocity_direction (tangents h 0 hi.1).domain _).symm)

lemma contact_pole (P : Seed h x ys τ e g v) (hw : B.δ < W.radius) :
    Tendsto (fun i => pole ip 0 (contact p 0 m (ys i)))
      atTop (𝓝 (pole ip 0 (contact p 0 m x))) := by
  obtain ⟨hk,hn⟩ := sample_positive h W.path 0 P.base
  have hk' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hk
  have hn' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/8) hn
  have hp := mul_pos hk' hn'
  have hh := (contact_kappa P hw).mul (contact_nu P hw)
  exact tendsto_const_nhds.div (hh.rpow_const (Or.inl hp.ne'))
    (eta_positive hp).ne'

end FoldExit.Restart
