module

public import Solution.Probe.ProbeTrace

public section

/-! # Recovering the slow-pair law on every admissible joint sequence -/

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

theorem slow_limit {P : Base h x j α false} (H : Responds P R₁ d f) (hi : I.idx = some d)
    (J : Upper.Context h) (hw : B.δ < W.radius) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0)) (hr : regime p false d N e)
    (ha : allowed lam) (hlam : approaches (fun i => e i*μ p (N i)) lam) :
    Tendsto (quotient m x (waves p false x j α ∘ N) e (slowUnit p d α N))
      atTop (𝓝 (derivative B m (down p x.2) (f lam))) := by
  obtain ⟨_,_,q₀⟩ := SmoothInput.interval_exists J
  have A := slow_data (P:=P) H hi hw q₀ hn
  have hb := slow_based (P:=P) H hi J hw hn A
  obtain ⟨hg,hμ,_⟩ := slow_rates ip.rp.fc.fb.hL h.hh P.pos hn d
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  have hp : ∀ᶠ i in atTop, 0 < (slowUnit p d α N ∘ φ) i :=
    (hg.comp hφ).eventually self_mem_nhdsWithin
  by_cases hf : Tendsto (fun i => (slowUnit p d α N ∘ φ) i / η ((e ∘ φ) i)^2) atTop (𝓝 0)
  · have hr' := restrict_regime hr hφ
    have hc := slow_covered hr'
    have ht := H (hn.comp hφ) (he.comp hφ) hr' hc ha (Wide.rates_subseq hlam hφ)
    exact ⟨id,(P.ready hi (hn.comp hφ) (he.comp hφ) hc).transfer ⟨he.comp hφ,hp,hf⟩ ht J hw⟩
  obtain ⟨ψ,hψ,C,hc⟩ := Wide.coarser (he.comp hφ) hp hf
  have ht := hφ.comp hψ
  have hm := ((hn.comp ht).eventually (eventually_gt_atTop 0)).mono fun _ hi =>
    (mu_pos ip.rp.fc.fb.hL hi).le
  have h₁ := Wide.squeeze_rate (he.comp ht) hm (hμ.comp ht) (hc.mono fun _ hi => hi.2)
  have h₂ := (A.subseq ht).wide (he.comp ht) (hψ.eventually hp) (hc.mono fun _ hi => hi.1)
  have h₃ := h₂.add (hb.comp ht)
  rw [zero_add] at h₃
  rw [Wide.rate_zero (Wide.rates_subseq hlam ht) h₁]
  exact ⟨ψ,h₃.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)⟩

theorem time_limit {P : Base h x j α fast} (H : Responds P R₁ d f) (hi : I.idx = some d)
    (J : Upper.Context h) (hw : B.δ < W.radius) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0)) (hr : regime p fast d N e) (hc : Covers p d fast N e)
    (ha : allowed lam) (hlam : approaches (fun i => e i*μ p (N i)) lam) :
    Tendsto (Separation.signal p m fast d j x α N e)
      atTop (𝓝 (derivative B m (down p x.2) (f lam)).1) := by
  have ht : Tendsto (quotient m x (waves p fast x j α ∘ N) e (unitSeq p fast d α N e))
      atTop (𝓝 (derivative B m (down p x.2) (f lam))) := by
    cases fast
    · exact slow_limit (P:=P) H hi J hw hn he hr ha hlam
    exact (P.ready hi hn he hc).transfer (fast_fine ip.rp.fc.fb.hL h.hh P.pos hn he d)
      (H hn he hr hc ha hlam) J hw
  refine ht.fst_nhds.congr' (Eventually.of_forall fun i => ?_)
  simp only [quotient,Prod.smul_fst,Prod.fst_sub,smul_eq_mul,Separation.signal,div_eq_inv_mul]
  rfl

end FoldExit.Probe
