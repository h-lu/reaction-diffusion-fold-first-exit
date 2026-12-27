module

public import Solution.Probe.ProbeControl

@[expose] public section

/-! # Lifting a single weak slow response to the full exit -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Probe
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
open FoldExit.Separation FoldExit.Injection FoldExit.Leakage
variable {fast : Bool} {d l : ℕ} {α : ℝ} {D₁ : Box} {R₁ : Linearized W (down p x.2)}

def Trace (_h : Setup ip B m E b θ I) (x : Input) (ys : ℕ → Input)
    (e g : ℕ → ℝ) (R₁ : Linearized W (down p x.2)) (u : X) :=
  ∃ s > (0:ℝ), 2*s ≤ θ ∧ ∃ k, Tendsto (fun i => lower p k (snapshot m x ys e g s i))
    atTop (𝓝 (lower p k (R₁.path (QCLM u) s)))

lemma Ready.seed (P : Ready h d x ys N e g) (hf : Fine e g) (ht : Trace h x ys e g R₁ u) :
    ∃ s, Seed h x ys s e g (R₁.path (QCLM u) s) := by
  obtain ⟨s,hs,hs',k,hk⟩ := ht
  have hs₀ : s ∈ Ioc 0 θ := ⟨hs,by linarith only [hs,hs']⟩
  refine ⟨s,hf,P.live.exists.choose_spec.base,hs,hs',?_,?_,P.strong hs₀ hk⟩
  · exact (P.truncate (t:=2*s) ⟨by positivity,hs'⟩).mono fun _ hi =>
      ⟨hi.perturbed,hi.param,hi.live⟩
  obtain ⟨C,hC,hb⟩ := P.gap hs₀ 2
  exact ⟨C,hC,hb.mono fun i hi => by
    simpa only [atDistance,ux,vx,Pi.zero_apply,add_zero] using hi⟩

theorem Ready.transfer (P : Ready h d x ys N e g) (hf : Fine e g)
    (ht : Trace h x ys e g R₁ u) (J : Upper.Context h) (hw : B.δ < W.radius) :
    Tendsto (quotient m x ys e g) atTop (𝓝 (derivative B m (down p x.2) u)) := by
  obtain ⟨s,S⟩ := P.seed hf ht
  unfold derivative
  rw [(ball_member h.hh hw S.base).base_variation R₁ |>.fderiv]
  exact passage_limit J hw R₁ u S

end FoldExit.Probe
