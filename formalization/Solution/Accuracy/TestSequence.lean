module

public import Solution.Accuracy.BaireBall

public section

/-! # Reduction of the criteria to compact accuracy and local divergence -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
variable {p : Model} {B : Box} {m : Family} {o : Obs} {d i j k n : ℕ}
    {C c E ε s t : ℝ} {a b e τ : ℕ → ℝ} {N : ℕ → ℕ}
    {f g : ℕ → Input → ℝ} {K : Set Input} {x : Input}

lemma discrepancy_nonneg (hu : realizes p B m E) (hx : x ∈ ball p B)
    (he : ε ∈ Ioo 0 E) (n : ℕ) (o : Obs) : 0 ≤ discrepancy p n m o ε x := by
  cases o
  · exact abs_nonneg _
  · exact norm_nonneg _
  · exact Estimate.nonneg _
  · exact (spatial_nonneg _ _ _).trans (sync_initial hu hx he n 0)
  exact (spatial_nonneg _ _ _).trans (sync_initial hu hx he n 1)

lemma sequence_criteria (hu : realizes p B m E) (h : sharp p B m E d)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0)) (hτ : Tendsto τ atTop (𝓝[>] 0))
    (hc : ∀ K ⊆ ball p B, IsCompact K → uniform K (fun i => discrepancy p (N i) m o (e i))
      (fun i => scale p (N i) d (e i) false o))
    (hr : ¬ boundedRatio (fun i => scale p (N i) d (e i) false o) τ →
      residual p B (fun i => discrepancy p (N i) m o (e i)) τ) :
    criteria p B (fun i => discrepancy p (N i) m o (e i))
      (fun i => scale p (N i) d (e i) false o) τ := by
  have ha : ∀ᶠ i in atTop, ∀ x ∈ ball p B, 0 ≤ discrepancy p (N i) m o (e i) x :=
    (he.eventually (Ioo_mem_nhdsGT hu.1)).mono fun _ hi _ hx => discrepancy_nonneg hu hx hi _ _
  exact ⟨uniform_criterion h hu.1 hn he hτ o,
    ⟨fun hv => Classical.byContradiction fun hb => residual_failure (hr hb) hv,compact_ratio ha hτ hc⟩,
    fun hb K hk hK => uniform_trans (hc K hk hK) hb,hr⟩

end FoldExit.Accuracy
