module

public import Solution.Sensitivity.BaseVariation

public section

/-! # Continuity of the variational coefficient away from contact -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sensitivity
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
variable {W : Domain ip B m}

lemma Member.compact_operator (hw : Member W w) (hs : s ∈ Ico 0 (orbit m w).T) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 w, Member W u → ∀ t ∈ Icc 0 s,
      ‖coefficient ip (orbit m u) t-coefficient ip (orbit m w) t‖ ≤ ε := by
  have hk := isCompact_Icc.image_of_continuousOn
    (hw.equation.2.1.mono (Icc_subset_Icc_right hs.2.le))
  have hc := hk.uniformContinuousAt_of_continuousAt (fderiv ℝ (reaction ip))
    (by
      rintro _ ⟨t,ht,rfl⟩
      exact ((hw.regular (initial_segment hs ht)).fderiv_right
        (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuousAt) (Metric.dist_mem_uniformity he)
  obtain ⟨δ,hδ,hr⟩ := Metric.uniformity_basis_dist.mem_iff.mp hc
  filter_upwards [before_contact hw hs.2,small_cost w (growth (stabilityCost ip)) hδ]
    with u ht hb hu t hx
  have hv := common_bound hu hw (t:=t) ⟨hx.1,hx.2.trans (ht hu).le⟩
  rw [← dist_eq_norm,dist_comm]
  exact (hr (a:=((orbit m w).path t,(orbit m u).path t))
    (show dist ((orbit m w).path t) ((orbit m u).path t) < δ by rw [dist_comm,dist_eq_norm]; exact hv.trans_lt hb) ⟨t,hx,rfl⟩).le

lemma operator_split (A D : X →L[ℝ] X) (u v : X)
    (hd : ‖A-D‖ ≤ δ) (hl : ‖D‖ ≤ L) (hb : ‖u‖ ≤ M) (hδ : 0 ≤ δ) :
    ‖A u-D v‖ ≤ δ*M+L*‖u-v‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D u) _).trans (add_le_add ?_ ?_)
  · rw [← sub_apply]
    exact ((A-D).le_opNorm _).trans (mul_le_mul hd hb (norm_nonneg _) hδ)
  rw [← map_sub]
  exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

end FoldExit.Sensitivity
