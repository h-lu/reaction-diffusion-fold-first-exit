module

public import Solution.Regularity.SpatialChain

public section

/-! # Uniform composition and the highest derivative in mean square -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularity
open FoldExit.Spectral

open MeasureTheory
variable {p : Model} {f g u v : ℝ → ℝ} {w y : X} {D A B C M R K L t s : ℝ}
    {k i j n N : ℕ} {b : Bool}
variable {r : Reaction} {e : ℝ}

theorem sup_composition (h : regularOn r R) (k : ℕ) (A : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ {f g : ℝ → ℝ} {e D : ℝ}, inDomain f g e R →
      SupJet k f A D → SupJet k g A D → SupJet k (evaluate r f g e) C D := by
  induction k generalizing r with
  | zero =>
    obtain ⟨C,hc,hb⟩ := h.bound
    exact ⟨C,hc,fun hi hf hg => jet.zero (zero_le_one.trans hc) hf.2.1
      (h.continuous hi hf.base.1 hg.base.1) (fun x => hb _ (hi x))⟩
  | succ k ih =>
    obtain ⟨C,hc,hb⟩ := h.bound
    obtain ⟨U,_,hu⟩ := ih (h.partial (1,0,0))
    obtain ⟨V,_,hv⟩ := ih (h.partial (0,1,0))
    let K := 2*(4^k*U*A+4^k*V*A)
    refine ⟨max C K,hc.trans (le_max_left _ _),?_⟩
    intro f g e D hi hf hg
    obtain ⟨hd,he⟩ := h.chain hi hf.succ.1 hg.succ.1
    apply jet.step ((zero_le_one.trans hc).trans (le_max_left _ _)) hd
      (fun x => (hb _ (hi x)).trans (le_max_left _ _))
    rw [he]
    have hu' := hu hi (hf.trim (Nat.le_succ _)) (hg.trim (Nat.le_succ _))
    have hv' := hv hi (hf.trim (Nat.le_succ _)) (hg.trim (Nat.le_succ _))
    refine sup_mono (jet.add top_rule (jet.mul top_rule hu' hf.succ.2)
      (jet.mul top_rule hv' hg.succ.2)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right C K) (zero_le_one.trans hf.2.1))
    exact le_of_eq (by unfold K; ring)

theorem derivative_composition (hL : 0 < p.L) (h : regularOn r R) (k : ℕ)
    (A : ℝ) (B : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ {f g : ℝ → ℝ} {e D : ℝ}, inDomain f g e R →
      Differentiable ℝ f → Differentiable ℝ g → SupJet k f A D → SupJet k g A D →
      EnergyJet p k (deriv f) B D → EnergyJet p k (deriv g) B D →
      EnergyJet p k (deriv (evaluate r f g e)) C D := by
  obtain ⟨U,_,hu⟩ := sup_composition (h.partial (1,0,0)) k A
  obtain ⟨V,_,hv⟩ := sup_composition (h.partial (0,1,0)) k A
  refine ⟨max 1 (2*(4^k*U*B+4^k*V*B)),le_max_left _ _,?_⟩
  intro f g e D hi hf hg hf' hg' hu' hv'
  rw [(h.chain hi hf hg).2]
  exact square_mono (jet.add (square_rule hL)
    (jet.mul (square_rule hL) (hu hi hf' hg') hu')
    (jet.mul (square_rule hL) (hv hi hf' hg') hv')) (le_max_right _ _)

end FoldExit.Regularity
