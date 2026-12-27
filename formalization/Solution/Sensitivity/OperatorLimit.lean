module

public import Solution.Sensitivity.CompareEvolution

public section

/-! # Operator norm continuity at a moving terminal time -/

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

lemma Member.terminal_operator (hw : Member W w) (P : Linearized W w) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 w, Member W u → ∀ R : Linearized W u, ‖R.final-P.final‖ ≤ ε := by
  let K := 2*W.op.linear
  have hd : 0 < ε/4 := by positivity
  obtain ⟨s,hs,h₁,_⟩ := tail_small hw.time.1 K K hd
  have hc : Continuous (fun t => 2*Real.sqrt (t-s)*K*growth K) := by fun_prop
  obtain ⟨δ,hδ,hr⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.eventually (gt_mem_nhds h₁))
  have hg := growth_pos K
  have hp := sub_pos.mpr hs.2
  filter_upwards [hw.fixed_operator P hs hd,before_contact hw hs.2,small_cost w (timeCost ip) hδ,
    small_cost w (timeCost ip) (mul_pos (div_pos hd hg) hp)] with u hf ht hb hm hu R
  have hs' : s ∈ Ico 0 (orbit m u).T := ⟨hs.1,(ht hu).trans_le (min_le_left _ _)⟩
  have hn := sub_nonneg.mpr hs'.2.le
  have h₂ : 2*Real.sqrt ((orbit m u).T-s)*K*growth K < ε/4 :=
    hr (a:=(orbit m u).T) (by rw [Metric.mem_ball,Real.dist_eq]; exact (time_bound hu hw).trans_lt hb)
  refine ContinuousLinearMap.opNorm_le_bound _ he.le fun y => ?_
  have h₃ := (R.tail y hs').trans (mul_le_mul_of_nonneg_right h₂.le (norm_nonneg y))
  have h₄ := (heat_difference p hn _ _).trans (hf hu R y)
  have h₅ : ‖heat p ((orbit m u).T-s) (P.path y s)-heat p ((orbit m w).T-s) (P.path y s)‖ ≤
      ε/4*‖y‖ := by
    refine (heat_change_abs p hn hp _).trans ?_
    rw [sub_sub_sub_cancel_right]
    refine (mul_le_mul ((div_le_iff₀ hp).mpr ((time_bound hu hw).trans hm.le))
      (P.stable _ hs) (norm_nonneg _) (div_pos hd hg).le).trans ?_
    rw [← mul_assoc,div_mul_cancel₀ _ hg.ne']
  have h₆ := (P.tail y hs).trans (mul_le_mul_of_nonneg_right h₁.le (norm_nonneg y))
  rw [norm_sub_rev] at h₆
  have ha := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₅ h₆)
  have hh := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₄ ha)
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₃ hh)).trans_eq (by ring)

lemma terminal_operator_limit {f : ι → X} (hw : Member W w) (P : Linearized W w)
    (hf : Tendsto f l (𝓝 w)) (hu : ∀ᶠ i in l, Member W (f i))
    (R : ∀ i, Linearized W (f i)) :
    Tendsto (fun i => (R i).final) l (𝓝 P.final) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hu,hf.eventually (hw.terminal_operator P (half_pos he))] with i hi hh
  rw [dist_eq_norm]
  exact (hh hi (R i)).trans_lt (half_lt_self he)

end FoldExit.Sensitivity
