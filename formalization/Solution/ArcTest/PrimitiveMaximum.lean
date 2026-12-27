module

public import Solution.ArcTest.CorrectedSlope

@[expose] public section

/-! # Choosing the amplitude at a maximum of the divided primitive -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.ArcTest

set_option autoImplicit false

variable {f g u v y z A V H D M P F G : ℝ → ℝ}
  {s t x a b c d k l r ε δ α β σ η : ℝ}

open Real

def peak (H : ℝ → ℝ) (s : ℝ) :=
  H s ≠ 0 ∧ ∀ r ∈ Icc (0:ℝ) 1, H (s*r) / H s ≤ r

lemma peak_of_max (hz : H 0 = 0) (hs : H s ≠ 0)
    (hm : ∀ r ∈ Icc (0:ℝ) 1, |H (s*r) / (s*r)| ≤ |H s / s|) : peak H s := by
  refine ⟨hs,?_⟩
  intro r hr
  rcases hr.1.eq_or_lt with he|hp
  · subst r; simp [hz]
  have hn : s ≠ 0 := fun h => hs (h ▸ hz)
  have hineq := hm r hr
  rw [abs_div,abs_mul,abs_of_pos hp,abs_div,div_le_div_iff₀
    (mul_pos (abs_pos.mpr hn) hp) (abs_pos.mpr hn)] at hineq
  apply (le_abs_self _).trans
  rw [abs_div,div_le_iff₀ (abs_pos.mpr hs)]
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hn)
  exact hineq.trans_eq (by ring)

lemma peak_near (h₀ : H 0 = 0) (hd : HasDerivAt H 0 0)
    (hc : ∀ᶠ t in 𝓝 (0:ℝ), ContinuousAt H t)
    (hn : ¬ ∀ᶠ t in 𝓝 (0:ℝ), H t = 0) :
    ∃ᶠ s in 𝓝[≠] (0:ℝ), peak H s := by
  have he : dslope H 0 = fun x => H x/x := by
    ext x
    rcases eq_or_ne x 0 with rfl|hx
    · rw [dslope_same,hd.deriv,div_zero]
    rw [dslope_of_ne H hx,slope_def_field,h₀,sub_zero,sub_zero]
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ContinuousAt (fun x => |H x/x|) t := by
    filter_upwards [hc] with t hh
    refine ContinuousAt.abs ?_
    rw [← he]
    rcases eq_or_ne t 0 with rfl|hn'
    · exact continuousAt_dslope_same.mpr hd.differentiableAt
    exact (continuousAt_dslope_of_ne hn').mpr hh
  intro h
  have hb := ht.and (eventually_nhdsWithin_iff.mp h)
  obtain ⟨a,ha,hh⟩ := Metric.mem_nhds_iff.mp hb
  obtain ⟨t,ht,ht'⟩ := (show ∃ᶠ t in 𝓝 (0:ℝ), H t ≠ 0 by
    intro he; exact hn (he.mono fun _ hz => not_not.mp hz)).and_eventually
      (Metric.ball_mem_nhds _ ha) |>.exists
  rw [dist_zero_right,Real.norm_eq_abs] at ht'
  have hi (x : ℝ) (hx : x ∈ Icc (-|t|) |t|) := hh (show x ∈ Metric.ball (0:ℝ) a by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    exact (abs_le.mpr hx).trans_lt ht')
  have hct : ContinuousOn (fun x => |H x/x|) (Icc (-|t|) |t|) :=
    fun x hx => (hi x hx).1.continuousWithinAt
  have hmem : t ∈ Icc (-|t|) |t| := abs_le.mp le_rfl
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨t,hmem⟩ hct
  have hpos : 0 < |H s / s| :=
    (abs_pos.mpr (div_ne_zero ht (show t ≠ 0 from fun he => ht (he ▸ h₀)))).trans_le (hm hmem)
  have hs₀ := (div_ne_zero_iff.mp (abs_pos.mp hpos))
  apply (hi s hs).2 hs₀.2
  apply peak_of_max h₀ hs₀.1
  intro r hr
  apply hm
  apply abs_le.mp
  rw [abs_mul,abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hr.2).trans (abs_le.mpr hs)

end FoldExit.ArcTest
