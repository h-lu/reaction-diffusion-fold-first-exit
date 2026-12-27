module

public import Solution.Outgoing.EvolutionStep

@[expose] public section

/-! # Right slopes of a terminal response after subtracting the primitive -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming MeasureTheory
variable {p : Model} {n : ℕ} {A : ℝ → X →L[ℝ] X} {s t T C l d a b K : ℝ} {u v w : X}
    {y z f g F : ℝ → X} {Y Z : ℝ → ℝ → X}

def incrementBound (F f : ℝ → X) (a d s : ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ t in 𝓝[>] s,
    ‖F t-F s-(t-s) • f s‖ ≤ Real.exp (a*t)*(d+ε)*(t-s)

lemma slope_error (hst : s < t) (h : ‖g t-g s-(t-s) • v‖ ≤ C*(t-s)) :
    ‖slope g s t-v‖ ≤ C := by
  have hp := sub_pos.mpr hst
  rw [slope_def_module,show (t-s)⁻¹ • (g t-g s)-v =
    (t-s)⁻¹ • (g t-g s-(t-s) • v) by rw [smul_sub _ _ ((t-s) • v),inv_smul_smul₀ hp.ne'],
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm]
  exact h

lemma slope_distance (hst : s < t) (F g : ℝ → X) (u v : X) :
    slope (fun x => ‖F x-g x-u‖) s t ≤ ‖slope F s t-v‖+‖slope g s t-v‖ := by
  have hp := sub_pos.mpr hst
  rw [slope_def_field]
  refine (div_le_div_of_nonneg_right (norm_sub_norm_le _ _) hp.le).trans ?_
  rw [← inv_mul_eq_div,show (t-s)⁻¹*‖F t-g t-u-(F s-g s-u)‖ =
    ‖(slope F s t-v)-(slope g s t-v)‖ by
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,slope_def_module,slope_def_module,
        ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
        show F t-g t-(F s-g s)=F t-F s-(g t-g s) by abel]]
  exact norm_sub_le _ _

lemma incrementBound.slope_le (h : incrementBound F f a d s)
    (hg : HasDerivAt g (f s) s) (u : X) (hr : Real.exp (a*s)*d < b) :
    ∃ᶠ t in 𝓝[>] s, slope (fun x => ‖F x-g x-u‖) s t < b := by
  have h₁ : ContinuousAt (fun ε => Real.exp (a*s)*(d+ε)) (0:ℝ) := by fun_prop
  obtain ⟨ε,hε,he⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
    ((h₁.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (show Real.exp (a*s)*(d+0) < b by simpa only [add_zero] using hr))).exists
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2
  have hc : ContinuousAt (fun t => Real.exp (a*t)*(d+ε)) s := by fun_prop
  have hb := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi s))).add
    (ht.sub_const (f s)).norm
  rw [sub_self,norm_zero,add_zero] at hb
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,h ε hε,hb.eventually_lt_const he] with t hst hv hh
  exact (slope_distance hst F g u (f s)).trans_lt
    ((add_le_add (slope_error hst hv) le_rfl).trans_lt hh)

end FoldExit.Outgoing
