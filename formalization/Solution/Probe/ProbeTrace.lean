module

public import Solution.Probe.ProbeBalance

@[expose] public section

/-! # The weak response criterion and the reduced limit at rate zero -/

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
  {J : Upper.Context h} {r : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
open FoldExit.Span FoldExit.Shift FoldExit.Match FoldExit.Sensitivity FoldExit.Relaxation
variable {W : Sensitivity.Domain ip B m} {H : ℕ} {N φ ψ : ℕ → ℕ} {ys : ℕ → Input} {e g ξ μ₀ : ℕ → ℝ}
variable {lam : Option ℝ} {hl : 0 < p.L} {F₀ : ℕ → Input → Exit} {τ E' : ℝ} {A₀ : Airy} {a₀ b₀ : Exit}
open FoldExit.Separation FoldExit.Injection FoldExit.Leakage
variable {fast : Bool} {d l : ℕ} {α : ℝ} {D₁ : Box} {R₁ : Linearized W (down p x.2)}
variable {f : Option ℝ → X}

def Responds (_P : Base h x j α fast) (R₁ : Linearized W (down p x.2)) (d : ℕ)
    (f : Option ℝ → X) : Prop :=
  ∀ {N : ℕ → ℕ} {e : ℕ → ℝ} {l : Option ℝ}, Tendsto N atTop atTop →
    Tendsto e atTop (𝓝[>] 0) → regime p fast d N e → Covers p d fast N e →
    allowed l → approaches (fun i => e i*μ p (N i)) l →
    Trace h x (waves p fast x j α ∘ N) e (unitSeq p fast d α N e) R₁ (f l)

lemma slow_data {P : Base h x j α false} (H : Responds P R₁ d f) (hi : I.idx = some d)
    (hw : B.δ < W.radius) (q : SmoothInput.Interval h E') (hn : Tendsto N atTop atTop) :
    Wide.Data p B m x (waves p false x j α ∘ N) AiryAsymp.standardAiry := by
  obtain ⟨hg,hμ,hq⟩ := slow_rates ip.rp.fc.fb.hL h.hh P.pos hn d
  have hr : regime p false d N (slowUnit p d α N) := hq
  have hc := slow_covered hr
  have ht := H (l:=some 0) hn hg hr hc (show (0:ℝ) ≤ 0 from le_rfl) hμ
  obtain ⟨s,S⟩ := (P.ready hi hn hg hc).seed (Wide.self_fine hg) ht
  exact Wide.data_of_seed S hw q

lemma slow_based {P : Base h x j α false} (H : Responds P R₁ d f) (hi : I.idx = some d)
    (J : Upper.Context h) (hw : B.δ < W.radius) (hn : Tendsto N atTop atTop)
    (A : Wide.Data p B m x (waves p false x j α ∘ N) AiryAsymp.standardAiry) :
    Tendsto (Wide.based p B m x (waves p false x j α ∘ N) (slowUnit p d α N))
      atTop (𝓝 (derivative B m (down p x.2) (f (some 0)))) := by
  obtain ⟨hg,hμ,hq⟩ := slow_rates ip.rp.fc.fb.hL h.hh P.pos hn d
  apply A.based_limit hg
  intro φ e' hφ hf hb
  have hμ' : ∀ᶠ i in atTop, 0 ≤ μ p (N (φ i)) :=
    ((hn.comp hφ).eventually (eventually_gt_atTop 0)).mono fun _ hi =>
      (mu_pos ip.rp.fc.fb.hL hi).le
  have hb' : ∀ᶠ i in atTop, e' i ≤ 1 * (slowUnit p d α N ∘ φ) i := by simpa only [one_mul,Function.comp_apply] using hb
  have hr : regime p false d (N ∘ φ) e' := Wide.squeeze_rate hf.eps
    (Eventually.of_forall fun _ => (pow_pos (q_pos _ _) _).le) (hq.comp hφ) hb'
  have hc := slow_covered hr
  have ht := H (l:=some 0) (hn.comp hφ) hf.eps hr hc (show (0:ℝ) ≤ 0 from le_rfl)
    (Wide.squeeze_rate hf.eps hμ' (hμ.comp hφ) hb')
  exact (P.ready hi (hn.comp hφ) hf.eps hc).transfer hf ht J hw

end FoldExit.Probe
