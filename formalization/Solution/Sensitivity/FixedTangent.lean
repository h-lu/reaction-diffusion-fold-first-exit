module

public import Solution.Sensitivity.CompactTangent

public section

/-! # First variation at a fixed time before contact -/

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

lemma Member.compact_residual (h : Member W w) (hs : s ∈ Ico 0 (orbit m w).T)
    (he : 0 < ε) :
    ∀ᶠ u in 𝓝 w, Member W u → ∀ t ∈ Icc 0 s,
      ‖reaction ip ((orbit m u).path t)-reaction ip ((orbit m w).path t)-
        coefficient ip (orbit m w) t ((orbit m u).path t-(orbit m w).path t)‖ ≤ ε*‖u-w‖ := by
  have hc := isCompact_Icc.image_of_continuousOn
    (h.equation.2.1.mono (Icc_subset_Icc_right hs.2.le))
  obtain ⟨δ,hδ,hr⟩ := compact_expansion (F:=reaction ip) hc
    (by rintro _ ⟨t,ht,rfl⟩; exact h.regular (initial_segment hs ht))
    (div_pos he (growth_pos (stabilityCost ip)))
  filter_upwards [before_contact h hs.2,small_cost w (growth (stabilityCost ip)) hδ]
    with u ht hu hu' t hx
  have hb := common_bound hu' h (t:=t) ⟨hx.1,hx.2.trans (ht hu').le⟩
  refine (hr _ ⟨t,hx,rfl⟩ _ (hb.trans_lt hu)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (growth_pos _),mul_right_comm ε ‖u-w‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb he.le

lemma Member.fixed_tangent (h : Member W w) (P : Linearized W w)
    (hs : s ∈ Ico 0 (orbit m w).T) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 w, Member W u →
      ‖(orbit m u).path s-(orbit m w).path s-P.path (u-w) s‖ ≤ ε*‖u-w‖ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (P.coeff.cont.mono (initial_segment hs))
  let L := max 1 C
  have hL : 0 < L := lt_max_of_lt_left one_pos
  have hd := div_pos he (Real.exp_pos (L*s))
  filter_upwards [h.compact_residual hs hd,before_contact h hs.2] with u hr ht hu
  have hs' : s ∈ Ico 0 (common m u w) := ⟨hs.1,ht hu⟩
  have ha := mul_nonneg hd.le (norm_nonneg (u-w))
  have H := mild_stability hs.1 hL ha
    (mild_mono (common_control hu h).eqn (initial_segment hs'))
    (mild_mono (P.solution (u-w)) (initial_segment hs))
  refine (H ?_ s (right_mem_Icc.mpr hs.1)).trans ?_
  swap
  · refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ha
      (hs.2.le.trans h.time.2)) (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc,mul_div_cancel₀ _ (Real.exp_pos _).ne']
  intro x hx
  refine (norm_sub_le_norm_sub_add_norm_sub _ (coefficient ip (orbit m w) x
    ((orbit m u).path x-(orbit m w).path x)) _).trans (add_le_add (hr hu x hx) ?_)
  rw [← map_sub]
  exact ((coefficient ip (orbit m w) x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_right _ _)) (norm_nonneg _))

end FoldExit.Sensitivity
