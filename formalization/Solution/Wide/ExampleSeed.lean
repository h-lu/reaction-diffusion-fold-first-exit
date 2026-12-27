module

public import Solution.Wide.WaveMassRates

public section

/-! # The incoming impulse for the polynomial model gives the required seed -/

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

lemma projected_sample (hl : 0 < p.L) (z : Chart) (a : ℝ) (v : X) (lam : Option ℝ) :
    QCLM (Sampling.signal hl z a v lam) = Sampling.signal hl z a v lam := by
  simp only [Sampling.signal,Sampling.mix,ContinuousLinearMap.comp_apply,QCLM_eq_Q,Q_idem]

lemma added_seed (D : Background h a v) (S : Kick.Slice J (flat a,v) H τ)
    (hH : p.h < H) (hl : 0 < p.L) (hn : Tendsto N atTop atTop)
    (hf : Fine e (massSeq p H N 1)) (ha : allowed lam)
    (hr : approaches (fun i => e i*μ p (N i)) lam)
    (hw : B.δ < W.radius) (R₁ : Linearized W (down p v)) :
    Seed h (flat a,v) (addedInput p a v H ∘ N) (τ/2) e (massSeq p H N 1)
      (R₁.path (QCLM (Sampling.signal hl (m.graph 0) a (down p v) lam)) (τ/2)) := by
  rw [projected_sample]
  have P := D.singular S hH hl hn hf.eps ha hr
  exact of_response ⟨S.short.1,S.localTime⟩ (P.live.mono fun _ hi => hi.toMotion) hf
    (D.singular_response S hH hl hn hf.eps ha hr hw R₁)

lemma fine_added (D : Background h a v) (S : Kick.Slice J (flat a,v) H τ)
    (hH : p.h < H) (hl : 0 < p.L) (hn : Tendsto N atTop atTop)
    (hf : Fine e (massSeq p H N 1)) (ha : allowed lam)
    (hr : approaches (fun i => e i*μ p (N i)) lam)
    (hw : B.δ < W.radius) (R₁ : Linearized W (down p v)) :
    Tendsto (quotient m (flat a,v) (addedInput p a v H ∘ N) e (massSeq p H N 1))
      atTop (𝓝 (Sampling.profile hl B m a v lam)) := by
  unfold Sampling.profile derivative
  rw [(ball_member h.hh hw D.base).base_variation R₁ |>.fderiv]
  exact passage_limit (x:=(flat a,v)) J hw R₁ _
    (added_seed D S hH hl hn hf ha hr hw R₁)

end FoldExit.Wide
