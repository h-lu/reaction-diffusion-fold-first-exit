module

public import Solution.Wide.CoarseDelay

public section

/-! # Continuity of the three delay components along a pair of incoming runs -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wide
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
open FoldExit.Span FoldExit.Shift FoldExit.Match FoldExit.Sensitivity FoldExit.Relaxation
variable {W : Sensitivity.Domain ip B m} {H : ℕ} {N φ ψ : ℕ → ℕ} {ys : ℕ → Input} {e g ξ μ₀ : ℕ → ℝ}
variable {lam : Option ℝ} {hl : 0 < p.L} {F₀ : ℕ → Input → Exit} {τ E' : ℝ} {A₀ : Airy} {a₀ b₀ : Exit}

lemma section_limit (P : Seed h x ys τ e g v) (hw : B.δ < W.radius) :
    Tendsto (fun i => sectionD (graph ip) (contact p 0 m (ys i)) B (contact p 0 m (ys i)).V)
      atTop (𝓝 (sectionD (graph ip) (contact p 0 m x) B (contact p 0 m x).V)) := by
  have hm := ball_member h.hh hw P.base
  have hi := (W.chart.2.2.2.2.2.2 _ hm.lower_terminal.1 _ hm.section_size).1
  have hc : ContDiffAt ℝ 5 ((graph ip).U B.ρ) (contact p 0 m x).v :=
    hi.2.2.2.2.1.comp (f:=fun v : X => (B.ρ,v)) _ (by fun_prop)
  have hd := (hc.fderiv_right (by norm_num : (2:WithTop ℕ∞)+1 ≤ 5)).continuousAt
  have ht := Phase.eval_limit (hd.tendsto.comp (Restart.contact_field P hw))
    (Restart.contact_velocity P hw)
  change Tendsto _ _ (𝓝 (sectionD _ (orbit m (down p x.2)) _ _))
  rw [← hm.section_variation.fderiv]
  refine ht.congr' (P.live.mono fun i h' => ?_)
  exact congrArg (fun D : X →L[ℝ] X => D (contact p 0 m (ys i)).V)
    (ball_member h.hh hw h'.1).section_variation.fderiv

theorem data_of_seed (P : Seed h x ys τ e g v) (hw : B.δ < W.radius)
    (q : SmoothInput.Interval h E') : Data p B m x ys AiryAsymp.standardAiry := by
  refine ⟨⟨E',q.range.1,q.series⟩,P.base,P.live.mono (fun _ hi => hi.1),?_⟩
  simp only [Function.comp_def,coefficient,W.eq,second]
  exact (Restart.contact_pole P hw).smul ((tendsto_const_nhds (x:=(1:ℝ))).prodMk_nhds
    ((Restart.contact_velocity P hw).prodMk_nhds (section_limit P hw)))

end FoldExit.Wide
