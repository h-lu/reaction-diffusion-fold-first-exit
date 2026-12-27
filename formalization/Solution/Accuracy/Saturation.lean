module

public import Solution.Accuracy.LocalPairs

public section

/-! # Saturation does not prevent residual divergence against a vanishing tolerance -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
variable {p : Model} {B : Box} {m : Family} {o : Obs} {d i j k n : ℕ}
    {C c E ε s t : ℝ} {a b e τ : ℕ → ℝ} {N : ℕ → ℕ}
    {f g : ℕ → Input → ℝ} {K : Set Input} {x : Input}
variable {U : Set ↥(ball p B)} {V : Set ↥U} {κ : ℕ → ℕ}

lemma product_zero (he : Tendsto e atTop (𝓝[>] 0)) (hτ : Tendsto τ atTop (𝓝[>] 0)) :
    Tendsto (fun i => e i*τ i) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨by simpa using (he.mono_right nhdsWithin_le_nhds).mul (hτ.mono_right nhdsWithin_le_nhds),?_⟩
  filter_upwards [he.eventually self_mem_nhdsWithin,hτ.eventually self_mem_nhdsWithin] with i h h'
  exact mul_pos h h'

lemma multiply_tolerance (he : Tendsto e atTop (𝓝[>] 0))
    (h : ¬ boundedRatio (fun i => a i/e i) τ) : ¬ boundedRatio a (fun i => e i*τ i) := by
  rintro ⟨C,hC,hb⟩
  apply h
  refine ⟨C,hC,?_⟩
  filter_upwards [he.eventually self_mem_nhdsWithin,hb] with i hi ht
  rw [div_le_iff₀ hi]
  exact ht.trans_eq (by ring)

lemma saturated_growth {M v z : ℝ} (hs : 0 < s) (ht : 0 < t) (he : 0 < ε)
    (hm : M*t < s) (hv : s*min 1 (v/ε) ≤ z) (h : M/s < v/(ε*t)) : M < z/t := by
  rw [lt_div_iff₀ ht]
  apply lt_of_lt_of_le _ hv
  rw [← div_lt_iff₀' hs,lt_min_iff]
  refine ⟨(div_lt_one hs).mpr hm,?_⟩
  rw [lt_div_iff₀ he]
  rw [lt_div_iff₀ (mul_pos he ht)] at h
  exact lt_of_eq_of_lt (by ring) h

theorem earlier_failure (hL : 0 < p.L) (hρ : 0 < B.ρ) (hu : realizes p B m E)
    (hc : continuousClock p B m) (hp : localPairs p B m d)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hτ : Tendsto τ atTop (𝓝[>] 0))
    (hb : ¬ boundedRatio (fun i => resolution p (N i) d (e i)/e i) τ) (j : ℕ) :
    residual p B (fun i => sync p (N i) m j (e i)) τ := by
  have hf := time_failure hL hu hc hp hn he (product_zero he hτ) (multiply_tolerance he hb)
  refine residual_transfer hf fun M => ⟨M/rise B.ρ,?_⟩
  have ht := (hτ.mono_right nhdsWithin_le_nhds).const_mul M
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (rise_pos hρ)),he.eventually hc,
    he.eventually (Ioo_mem_nhdsGT hu.1),hτ.eventually self_mem_nhdsWithin] with i hm hs hi hi' x hx h
  exact saturated_growth (rise_pos hρ) hi' hi.1 hm (sync_earlier hu hi hx hs.1 _ _) h

theorem simultaneous_failure (ha : admissible p) (hr : 0 < B.r) (hd : 0 < B.δ) (hρ : 0 < B.ρ)
    (hu : realizes p B m E) (hc : continuousClock p B m) (hp : localPairs p B m d)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hτ : Tendsto τ atTop (𝓝[>] 0)) (hj : j ≤ 1)
    (hb : ¬ boundedRatio (fun i => tail p (N i) j+resolution p (N i) d (e i)/e i) τ) :
    residual p B (fun i => sync p (N i) m j (e i)) τ := by
  by_cases ht : boundedRatio (fun i => tail p (N i) j) τ
  · exact earlier_failure ha.1 hρ hu hc hp hn he hτ (fun h => hb (bounded_add ht h)) j
  exact tail_failure ha.2.1 hr hd hj hu hn he hτ ht

end FoldExit.Accuracy
