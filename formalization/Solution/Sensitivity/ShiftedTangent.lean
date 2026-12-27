module

public import Solution.Sensitivity.CommonRestart

public section

/-! # Operator approximation at the common contact followed by free heat -/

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

lemma tail_small (hT : 0 < T) (K L : ℝ) (he : 0 < ε) :
    ∃ s ∈ Ico 0 T, 2*Real.sqrt (T-s)*K*growth K < ε ∧
      2*Real.sqrt (T-s)*L*growth L < ε := by
  have h (C : ℝ) : ∀ᶠ s in 𝓝[<] T, 2*Real.sqrt (T-s)*C*growth C < ε := by
    have hc : Continuous (fun s => 2*Real.sqrt (T-s)*C*growth C) := by fun_prop
    exact (hc.continuousAt.eventually (gt_mem_nhds
      (by simpa using he : 2*Real.sqrt (T-T)*C*growth C < ε))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,hk,hl⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hT)).and
    ((h K).and (h L))).exists
  exact ⟨s,Ioo_subset_Ico_self hs,hk,hl⟩

lemma Member.move_heat (hw : Member W w) (P : Linearized W w)
    (hs : s ∈ Ico 0 (orbit m w).T) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 w, Member W u →
      ‖heat p ((orbit m u).T-s) (P.path (u-w) s)-
        heat p ((orbit m w).T-s) (P.path (u-w) s)‖ ≤ ε*‖u-w‖ := by
  have hr := sub_pos.mpr hs.2
  have hg := growth_pos (2*W.op.linear)
  filter_upwards [before_contact hw hs.2,small_cost w (timeCost ip)
    (mul_pos (div_pos he hg) hr)] with u ht hb hu
  have hn := sub_nonneg.mpr ((ht hu).le.trans (min_le_left _ _))
  refine (heat_change_abs p hn hr _).trans ?_
  rw [sub_sub_sub_cancel_right]
  refine (mul_le_mul ((div_le_iff₀ hr).mpr ((time_bound hu hw).trans hb.le))
    (P.stable _ hs) (norm_nonneg _) (div_pos he hg).le).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hg.ne']

theorem Member.shifted_tangent (hw : Member W w) (P : Linearized W w) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 w, Member W u → ‖shiftJump p m u w-P.final (u-w)‖ ≤ ε*‖u-w‖ := by
  have hd : 0 < ε/4 := by positivity
  obtain ⟨s,hs,h₁,h₄⟩ := tail_small hw.time.1 (stabilityCost ip) (2*W.op.linear) hd
  filter_upwards [before_contact hw hs.2,hw.fixed_tangent P hs hd,hw.move_heat P hs hd]
    with u ht hf hg hu
  have hn := sub_nonneg.mpr ((ht hu).le.trans (min_le_left _ _))
  have h₁' := (shifted_restart hu hw ⟨hs.1,ht hu⟩).trans
    (mul_le_mul_of_nonneg_right h₁.le (norm_nonneg _))
  have h₂' := (heat_difference p hn _ _).trans (hf hu)
  have h₄' := (P.tail (u-w) hs).trans (mul_le_mul_of_nonneg_right h₄.le (norm_nonneg _))
  rw [norm_sub_rev] at h₄'
  have hb := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hg hu) h₄')
  have hc := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₂' hb)
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁' hc)).trans_eq (by ring)

end FoldExit.Sensitivity
