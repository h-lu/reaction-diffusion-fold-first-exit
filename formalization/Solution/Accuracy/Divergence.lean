module

public import Solution.Accuracy.Saturation

public section

/-! # The five residual divergence statements from local separation -/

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

theorem all_failure (ha : admissible p) (hr : 0 < B.r) (hd : 0 < B.δ) (hρ : 0 < B.ρ)
    (hu : realizes p B m E) (hc : continuousClock p B m) (hp : localPairs p B m d)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hτ : Tendsto τ atTop (𝓝[>] 0))
    (hb : ¬ boundedRatio (fun i => scale p (N i) d (e i) false o) τ) :
    residual p B (fun i => discrepancy p (N i) m o (e i)) τ := by
  have ht := time_failure ha.1 hu hc hp hn he hτ
  have hf {j : ℕ} := simultaneous_failure (j:=j) ha hr hd hρ hu hc hp hn he hτ
  cases o
  · exact ht hb
  · refine residual_mono (ht hb) hτ ?_
    filter_upwards [he.eventually (Ioo_mem_nhdsGT hu.1)] with i hi x hx
    exact (exit_order hu hx hi _).1
  · refine residual_mono (ht hb) hτ ?_
    filter_upwards [he.eventually (Ioo_mem_nhdsGT hu.1)] with i hi x hx
    exact (exit_order hu hx hi _).1.trans (exit_order hu hx hi _).2
  · exact hf (by decide : 0 ≤ 1) hb
  exact hf (le_refl 1) hb

end FoldExit.Accuracy
