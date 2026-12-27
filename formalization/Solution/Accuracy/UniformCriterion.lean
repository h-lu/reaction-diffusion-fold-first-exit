module

public import Solution.Accuracy.UniformRatio

public section

/-! # The uniform criterion and small errors on compact subsets -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
variable {p : Model} {B : Box} {m : Family} {o : Obs} {d i j k n : ℕ}
    {C c E ε s t : ℝ} {a b e τ : ℕ → ℝ} {N : ℕ → ℕ}
    {f g : ℕ → Input → ℝ} {K : Set Input} {x : Input}

theorem uniform_criterion (h : sharp p B m E d) (hE : 0 < E)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hτ : Tendsto τ atTop (𝓝[>] 0)) (o : Obs) :
    uniform (ball p B) (fun i => discrepancy p (N i) m o (e i)) τ ↔
      Tendsto (fun i => scale p (N i) d (e i) false o/τ i) atTop (𝓝 0) := by
  obtain ⟨c,hc,C,hC,k,_,hb⟩ := h
  have hv := he.eventually (Ioo_mem_nhdsGT hE)
  refine Iff.trans ?_ (capped_ratio p d N o he hτ)
  refine uniform_ratio hτ (hv.mono fun _ hi => (scale_pos _ _ _ hi.1 _ _).le) hc hC ?_
  filter_upwards [hn.eventually (eventually_ge_atTop k),hv] with i hi hie
  exact ((hb _ hi).2 _ hie).1 o

lemma uniform_trans (h : uniform K f a) (hb : boundedRatio a τ) :
    uniform K f τ := by
  obtain ⟨C,hC,hb⟩ := hb
  intro c hc
  filter_upwards [h _ (div_pos hc hC),hb] with i hi ht x hx
  exact (hi x hx).trans ((mul_le_mul_of_nonneg_left ht (div_pos hc hC).le).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ hC.ne']))

lemma fixed_of_compact (ha : ∀ᶠ i in atTop, ∀ x ∈ ball p B, 0 ≤ f i x)
    (hτ : Tendsto τ atTop (𝓝[>] 0))
    (hc : ∀ K ⊆ ball p B, IsCompact K → uniform K f τ) (hx : x ∈ ball p B) :
    Tendsto (fun i => f i x/τ i) atTop (𝓝 0) := by
  rw [ratio_zero hτ (ha.mono fun _ hi => hi _ hx)]
  exact fun c h => (hc {x} (singleton_subset_iff.mpr hx) isCompact_singleton c h).mono
    fun _ hi => hi x (mem_singleton x)

lemma compact_ratio (ha : ∀ᶠ i in atTop, ∀ x ∈ ball p B, 0 ≤ f i x)
    (hτ : Tendsto τ atTop (𝓝[>] 0))
    (hs : ∀ K ⊆ ball p B, IsCompact K → uniform K f a)
    (h : boundedRatio a τ) :
    ∀ x ∈ ball p B, Tendsto (fun i => f i x/τ i) atTop (𝓝 0) :=
  fun _ hx => fixed_of_compact ha hτ (fun K hk hc => uniform_trans (hs K hk hc) h) hx

end FoldExit.Accuracy
