module

public import Solution.Accuracy.TwoPowers

@[expose] public section

/-! # Assembly of the compact and local tests for all five observations -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
variable {p : Model} {B : Box} {m : Family} {o : Obs} {d i j k n : ℕ}
    {C c E ε s t : ℝ} {a b e τ : ℕ → ℝ} {N : ℕ → ℕ}
    {f g : ℕ → Input → ℝ} {K : Set Input} {x : Input}
variable {P P' : ℕ → ℝ} {L γ α : ℝ}

def compactAccuracy (p : Model) (B : Box) (m : Family) (d : ℕ) :=
  ∀ (N : ℕ → ℕ) (e : ℕ → ℝ), Tendsto N atTop atTop → Tendsto e atTop (𝓝[>] 0) →
    ∀ o, ∀ K ⊆ ball p B, IsCompact K → uniform K (fun i => discrepancy p (N i) m o (e i))
      (fun i => scale p (N i) d (e i) false o)

lemma power_criterion (hL : 0 < p.L) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0))
    (h : ∀ τ, Tendsto τ atTop (𝓝[>] 0) → criteria p B (fun i => discrepancy p (N i) m o (e i))
      (fun i => resolution p (N i) d (e i)) τ) :
    powers p B m d N e o := by
  intro γ hg err τ prod
  obtain ⟨h₁,h₂⟩ := power_tests hL hn he hg d
  obtain ⟨hu,hf,_⟩ := h τ (power_tolerance he hg)
  exact ⟨hu.trans h₁,hf.trans h₂⟩

theorem targets_from_tests (ha : admissible p) (hr : 0 < B.r) (hd : 0 < B.δ) (hρ : 0 < B.ρ)
    (hu : realizes p B m E) (hc : continuousClock p B m) (h : sharp p B m E d)
    (hk : compactAccuracy p B m d) (hp : localPairs p B m d) :
    targets p B m d := by
  intro N e hn he
  have ht : ∀ τ, Tendsto τ atTop (𝓝[>] 0) → ∀ o,
      criteria p B (fun i => discrepancy p (N i) m o (e i))
        (fun i => scale p (N i) d (e i) false o) τ :=
    fun _ hτ o => sequence_criteria hu h hn he hτ (hk N e hn he o)
      (all_failure ha hr hd hρ hu hc hp hn he hτ)
  exact ⟨ht,power_criterion ha.1 hn he (fun τ hτ => ht τ hτ .time),
    power_criterion ha.1 hn he (fun τ hτ => ht τ hτ .slowField),
    power_criterion ha.1 hn he (fun τ hτ => ht τ hτ .triple)⟩

end FoldExit.Accuracy
