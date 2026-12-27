module

public import Solution.Outgoing.ForcedPath

@[expose] public section

/-! # Freezing the inhomogeneous term over a short right-hand interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming MeasureTheory
variable {p : Model} {n : ℕ} {A : ℝ → X →L[ℝ] X} {s t T C l d a b K : ℝ} {u v w : X}
    {y z f g F : ℝ → X} {Y Z : ℝ → ℝ → X}

def stepDiff (F y z : ℝ → X) (s t : ℝ) := F t-y t-(t-s) • z t

lemma step_rate (H : StableFlow p n A) (hy : Evolves p n A s u y) (hz : Evolves p n A s v z)
    (ht : t ∈ Ioo s 0) (hf : hasRates p F t w) :
    hasRates p (stepDiff F y z s) t (w-A t (y t)-(z t+(t-s) • A t (z t))) := by
  intro j
  have hv := ((hasDerivAt_id' t).sub_const s).mul (hz.mode H ht j)
  have he := ((hf j).sub (hy.mode H ht j).hasDerivWithinAt).sub hv.hasDerivWithinAt
  simp only [stepDiff,lp.coeFn_sub,lp.coeFn_add,lp.coeFn_smul,Pi.sub_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  exact he.congr_deriv (by ring)

lemma ForcedPath.short_step (h : ForcedPath p n A f F l d) (H : StableFlow p n A)
    (hc : ContinuousOn f (Iic 0)) (hs : s ∈ Ico l 0)
    (hy : Evolves p n A s (F s) y) (hz : Evolves p n A s (f s) z)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] s, ‖stepDiff F y z s t‖ ≤ (d+ε)*(t-s) := by
  have hf := h.continuous.mono (Icc_subset_Icc_left hs.1)
  have hv : ContinuousOn (stepDiff F y z s) (Icc s 0) :=
    (hf.sub hy.cont).sub ((continuousOn_id.sub continuousOn_const).smul hz.cont)
  have hr : stepDiff F y z s s = 0 := by
    rw [stepDiff,hy.initial,sub_self,sub_self,zero_smul,sub_zero]
  let R := fun t => f t-z t+A t (stepDiff F y z s t)
  have hR : ContinuousOn R (Icc s 0) :=
    ((hc.mono Icc_subset_Iic_self).sub hz.cont).add
      ((H.continuous.mono Icc_subset_Iic_self).clm_apply hv)
  have h₀ : ‖R s‖ < ε := by simpa only [R,hz.initial,hr,map_zero,sub_self,add_zero,norm_zero]
  have hg : ∀ᶠ x in 𝓝[>] s, ‖R x‖ < ε :=
    ((hR.norm s (left_mem_Icc.mpr hs.2.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (show Icc s 0 ∈ 𝓝[>] s from Icc_mem_nhdsGT hs.2))).eventually
        (gt_mem_nhds h₀)
  obtain ⟨b,hb,hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hs.2).mp hg
  filter_upwards [Ioo_mem_nhdsGT (show s < b from hb),Ioo_mem_nhdsGT hs.2] with t ht ht'
  refine rate_increment (p := p) ht.1.le (add_nonneg h.nonneg hε.le)
    (hv.mono (Icc_subset_Icc_right ht'.2.le)) hr ?_
  intro x hx
  have hx' : x ∈ Ioo s 0 := ⟨hx.1,hx.2.trans ht'.2⟩
  have h₁ : ‖R x‖ < ε := hsub ⟨hx.1,hx.2.trans ht.2⟩
  obtain ⟨W,hw,he⟩ := h.rates x ⟨hs.1.trans_lt hx.1,hx'.2⟩
  refine ⟨_,step_rate H hy hz hx' hw,?_⟩
  rw [show W-A x (y x)-(z x+(x-s) • A x (z x)) = (W-(f x+A x (F x)))+R x by
    unfold R stepDiff; rw [map_sub,map_sub,map_smul]; abel]
  exact (norm_add_le _ _).trans (add_le_add he h₁.le)

end FoldExit.Outgoing
