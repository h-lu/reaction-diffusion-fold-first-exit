module

public import Solution.Probe.ProbeWitness

@[expose] public section

/-! # Detection on the subsequences that realize the resolution -/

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
open FoldExit.Detection FoldExit.Accuracy
variable {F₁ : Option ℝ → Direction} {ρ : ℝ}

def Both (h : Setup ip B m E b θ I) (W : Sensitivity.Domain ip B m) (d : ℕ) :=
  ∀ fast : Bool, (fast = true → 0 < d) → ∃ F₁, Effective h W d fast F₁

theorem Both.pairs (A : Both h W d) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hi : I.idx = some d) (ha : a ∈ Ioc 0 (min B.r b)) (hδ : δ ∈ Ioc 0 (min B.δ b)) :
    localPairs p ⟨B.b,B.ρ,a,δ⟩ m d := by
  have hl := ip.rp.fc.fb.hL
  have hh := h.hh
  intro N e hn he
  obtain ⟨φ,hφ,fast,hr,C,hC,hf⟩ := choose_kind p d N he
  have hg : ∀ᶠ i in atTop, 0 ≤ e (φ i)*μ p (N (φ i)) := by
    filter_upwards [(tendsto_nhdsWithin_iff.mp (he.comp hφ)).2,
      (hn.comp hφ).eventually (eventually_gt_atTop 0)] with i hi hni
    exact mul_nonneg (show 0 < e (φ i) from hi).le (mu_pos hl hni).le
  obtain ⟨ψ,hψ,lam,h₀,h₁⟩ := extended_subsequence hg
  have hu := hφ.comp hψ
  have hr₁ := restrict_regime (N:=N ∘ φ) (e:=e ∘ φ) (φ:=ψ) hr hψ
  obtain ⟨F₁,hF⟩ := A fast (by intro he'; subst fast; exact hr₁)
  obtain ⟨j,_,x,hx,hy⟩ := hF.open_pair J hw hi ha hδ (hn.comp hu) (he.comp hu)
    hr₁ ⟨C,hC,hψ.eventually hf⟩ h₀ h₁
  obtain ⟨P,hp,ho,hx'⟩ := mem_nhds_iff.mp hy
  refine ⟨φ ∘ ψ,hu,patch p ⟨B.b,B.ρ,a,δ⟩ P,patch_open ho,⟨⟨x,hx.mem⟩,hx',hx⟩,?_⟩
  intro V hv hne
  exact local_separation (fast:=fast) (N:=N ∘ (φ ∘ ψ)) (e:=e ∘ (φ ∘ ψ)) hl hh (hn.comp hu) (he.comp hu) hC (hψ.eventually hf) ho hv hne
    (j:=j) (fun _ hy => hp hy)

end FoldExit.Probe
