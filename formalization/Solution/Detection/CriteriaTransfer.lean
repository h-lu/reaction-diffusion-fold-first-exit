module

public import Solution.SmoothInput.ExampleTransfer

@[expose] public section

/-! # The same PDE lower tests for the uniform bounds and the target criteria -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Detection
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
open FoldExit.SmoothInput
variable {D₁ : Box} {τ : ℕ → ℝ}

def detectsPairs (p : Model) (B : Box) (m : Family) (b : ℝ) (d : ℕ) :=
  ∀ r ∈ Ioc 0 (min B.r b), ∀ δ ∈ Ioc 0 (min B.δ b),
    detectable p ⟨B.b,B.ρ,r,δ⟩ m d

lemma both_observations (ha : admissible p) (J : Upper.Context h)
    (ht : ∀ d, I.idx = some d → detectsPairs p B m b d) :
    neighborhoods B E (fun D s => ∀ d, index p D = some d →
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
    exact ⟨m,hf.transfer J ha hi hr hd (local_pairs ha.1 h.hh (ht _ hi r hr δ hd))⟩

def detectionLaw (p : Model) :=
  ∀ {ip : IncomingParams p} {B : Box} {m : Family} {E b θ : ℝ} {I : Leakage.Branch}
    {h : Setup ip B m E b θ I}, Upper.Context h → ∀ W : Domain ip B m, B.δ < W.radius →
    ∀ d, I.idx = some d → detectsPairs p B m b d

theorem criteria (ha : admissible p) (hd : detectionLaw p) :
    nonAffine p (fun D f s d => sharp p D f s d ∧ targets p D f d) := by
  apply FoldExit.Entry.positive_index ha
  apply from_domain ha
  exact fun J W hw => both_observations ha J (hd J W hw)

lemma project_criterion {L L' : Box → Family → ℝ → ℕ → Prop}
    (ht : nonAffine p L) (hc : ∀ D f s d, L D f s d → L' D f s d) :
    nonAffine p L' := by
  obtain ⟨l,hl,h⟩ := ht
  refine ⟨l,hl,?_⟩
  intro b hb ρ hρ
  obtain ⟨hs,he,r,hr,δ,hd,E,hE,hh⟩ := h b hb ρ hρ
  refine ⟨hs,he,r,hr,δ,hd,E,hE,?_⟩
  intro r' hr' δ' hd'
  obtain ⟨h₀,h₁⟩ := hh _ hr' _ hd'
  refine ⟨h₀,?_⟩
  intro d hi
  obtain ⟨f,hf,hg⟩ := h₁ _ hi
  exact ⟨f,hf,hc _ _ _ _ hg⟩

end FoldExit.Detection
