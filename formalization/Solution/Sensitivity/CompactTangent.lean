module

public import Solution.Sensitivity.TerminalLipschitz

public section

/-! # Uniform linear approximation on a compact part of the lower graph -/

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

lemma compact_expansion {F : X → X} {C : Set X} (hc : IsCompact C)
    (hf : ∀ v ∈ C, ContDiffAt ℝ 2 F v) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ v ∈ C, ∀ u : X, ‖u-v‖ < δ →
      ‖F u-F v-fderiv ℝ F v (u-v)‖ ≤ ε*‖u-v‖ := by
  let S := {q : X × X | ‖F q.1-F q.2-fderiv ℝ F q.2 (q.1-q.2)‖ ≤ ε*‖q.1-q.2‖}
  let D := fun v : X => (v,v)
  have hi : D '' C ⊆ interior S := by
    rintro _ ⟨v,hv,rfl⟩
    have hd := hf v hv
    have h₁ := (hasStrictFDerivAt_iff_isLittleO.mp
      (hd.hasStrictFDerivAt_fderiv (by norm_num))).bound (half_pos he)
    have h₂ : Tendsto (fun q : X × X => fderiv ℝ F q.2) (𝓝 (v,v)) (𝓝 (fderiv ℝ F v)) :=
      (hd.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuousAt.tendsto.comp
        continuous_snd.continuousAt
    rw [mem_interior_iff_mem_nhds]
    change ∀ᶠ q in 𝓝 (v,v), q ∈ S
    filter_upwards [h₁,h₂.eventually (Metric.ball_mem_nhds _ (half_pos he))] with q hq hk
    rw [dist_eq_norm,norm_sub_rev] at hk
    change ‖F q.1-F q.2-fderiv ℝ F q.2 (q.1-q.2)‖ ≤ ε*‖q.1-q.2‖
    refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ F v (q.1-q.2)) _).trans ?_
    rw [← sub_apply]
    exact (add_le_add hq (((fderiv ℝ F v-fderiv ℝ F q.2).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)))).trans (by linarith)
  obtain ⟨δ,hδ,hsub⟩ := (hc.image (show Continuous D from continuous_id.prodMk continuous_id)).exists_thickening_subset_open isOpen_interior hi
  refine ⟨δ,hδ,fun v hv u hu => interior_subset (hsub (a:=(u,v)) (Metric.mem_thickening_iff.mpr
    ⟨(v,v),⟨v,hv,rfl⟩,?_⟩))⟩
  rw [Prod.dist_eq,dist_self,max_lt_iff,dist_eq_norm]
  exact ⟨hu,hδ⟩

lemma small_cost (w : X) (K : ℝ) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 w, K*‖u-w‖ < ε := by
  have hv : Continuous (fun u : X => K*‖u-w‖) := by fun_prop
  exact hv.continuousAt.eventually (gt_mem_nhds (by simpa using he : K*‖w-w‖ < ε))

lemma before_contact (h : Member W w) (hs : s < (orbit m w).T) :
    ∀ᶠ u in 𝓝 w, Member W u → s < common m u w := by
  filter_upwards [small_cost w (timeCost ip) (sub_pos.mpr hs)] with u hu hu'
  exact lt_min (by linarith only [(abs_lt.mp ((time_bound hu' h).trans_lt hu)).1]) hs

end FoldExit.Sensitivity
