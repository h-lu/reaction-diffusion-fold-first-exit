module

public import Solution.Probe.SelectedProbe

@[expose] public section

/-! # Joint criterion for the two sharp resolution theorems -/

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

lemma both_results (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (ht : ∀ d, I.idx = some d → Both h W d) :
    SmoothInput.neighborhoods B E (fun D s => ∀ d, index p D = some d →
      ∃ f, realizes p D f s ∧ sharp p D f s d ∧ targets p D f d) := by
  cases hi : I.idx with
  | none =>
    refine ⟨B.r,J.fast,B.δ,J.slow,E,⟨h.H.hE,le_rfl⟩,fun r _ δ _ d hd => ?_⟩
    have he : index p B = some d :=
      (Entry.point_index (B':=⟨B.b,B.ρ,r,δ⟩) rfl).trans hd
    exact absurd (he.symm.trans (J.idx.trans hi)) (by simp)
  | some d =>
    obtain ⟨s,C,M,f,hf⟩ := J.finite hi
    refine ⟨min B.r b,lt_min J.fast h.near.pos,min B.δ b,lt_min J.slow h.near.pos,
      s,hf.cut,?_⟩
    intro r hr δ hd d' hi'
    have he : index p B = some d' :=
      (Entry.point_index (B':=⟨B.b,B.ρ,r,δ⟩) rfl).trans hi'
    obtain rfl := Option.some.inj (he.symm.trans (J.idx.trans hi))
    exact ⟨m,hf.transfer J ha hi hr hd ((ht _ hi).pairs J hw hi hr hd)⟩

def probeLaw (p : Model) :=
  ∀ {ip : IncomingParams p} {B : Box} {m : Family} {E b θ : ℝ} {I : Leakage.Branch}
    {h : Setup ip B m E b θ I}, Upper.Context h → ∀ W : Sensitivity.Domain ip B m, B.δ < W.radius →
    ∀ d, I.idx = some d → Both h W d

theorem from_probes (ha : admissible p) (hd : probeLaw p) :
    nonAffine p (fun D f s d => sharp p D f s d ∧ targets p D f d) := by
  apply FoldExit.Entry.positive_index ha
  apply SmoothInput.from_domain ha
  exact fun J W hw => both_results ha J hw (hd J W hw)

end FoldExit.Probe
