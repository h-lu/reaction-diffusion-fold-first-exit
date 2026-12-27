module

public import Solution.Incoming.StripHelpers

public section

/-! # Linearized slow evolution on a compact time interval

Conjugating by exp(−2Lt) gives one contraction on the whole interval.
Only a bound for the operator coefficient enters the contraction factor.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

variable {p : Model} {n : ℕ} {T L : ℝ}

private lemma var_integrable {f : ℝ → X} (hf : ContinuousOn f (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun r => heat p (1*(t-r)) (f r)) volume 0 t :=
  (continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
    (fun r (hr : r ∈ Icc 0 t) => mul_nonneg zero_le_one (sub_nonneg.mpr hr.2))
    (hf.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1

private lemma var_integral {t D : ℝ} (hL : 0 < L) (hD : 0 ≤ D) (ht : 0 ≤ t)
    {f g : ℝ → X} (hi : IntervalIntegrable f volume 0 t) (hj : IntervalIntegrable g volume 0 t)
    (h : ∀ s ∈ Ioc 0 t, ‖f s - g s‖ ≤ L * (Real.exp (2*L*s)*D)) :
    Real.exp (-(2*L)*t) * ‖(∫ s in (0:ℝ)..t, f s) - ∫ s in (0:ℝ)..t, g s‖ ≤ (1/2:ℝ)*D := by
  rw [← intervalIntegral.integral_sub hi hj]
  have h2 : 0 < 2*L := by positivity
  calc
    _ ≤ Real.exp (-(2*L)*t) * ∫ s in (0:ℝ)..t, L*(Real.exp (2*L*s)*D) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ h)
        ((show Continuous (fun s => L*(Real.exp (2*L*s)*D)) by fun_prop).intervalIntegrable _ _)
    _ = L * (∫ s in (0:ℝ)..t, Real.exp (-(2*L)*(t-s))) * D := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
      have heq : (fun s => Real.exp (-(2*L)*(t-s))) =
          fun s => Real.exp (-(2*L)*t)*Real.exp (2*L*s) := by
        ext s
        rw [← Real.exp_add]
        congr 1
        ring
      rw [heq,intervalIntegral.integral_const_mul]
      ring
    _ ≤ L * (1/(2*L)) * D := by
      have hch := intervalIntegral.integral_comp_sub_left
        (fun r => Real.exp (-(2*L)*r)) t (a := 0) (b := t)
      rw [sub_self,sub_zero] at hch
      rw [hch]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (int_exp_neg_le h2) hL.le) hD
    _ = _ := by field_simp

private def liftVar (hT : 0 ≤ T) (L : ℝ) (y : C(Icc 0 T, X)) (t : ℝ) : X :=
  Real.exp (2*L*t) • y (Set.projIcc 0 T hT t)

private lemma liftVar_cont (hT : 0 ≤ T) (L : ℝ) (y : C(Icc 0 T, X)) :
    Continuous (liftVar hT L y) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    (y.continuous.comp continuous_projIcc)

private def varStep (p : Model) (hT : 0 ≤ T) (L : ℝ) (u : X)
    (A : ℝ → X →L[ℝ] X) (b : ℝ → X)
    (hA : ContinuousOn A (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (y : C(Icc 0 T, X)) : C(Icc 0 T, X) :=
  let src := fun t => A t (liftVar hT L y t) + b t
  have hs : ContinuousOn src (Icc 0 T) :=
    (hA.clm_apply (liftVar_cont hT L y).continuousOn).add hb
  ⟨fun t => Real.exp (-(2*L)*t.val) • (heat p (1*(t.val-0)) u +
      ∫ s in (0:ℝ)..t.val, heat p (1*(t.val-s)) (src s)),
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
      (((continuousOn_heat p u).comp_continuous
        (continuous_const.mul (continuous_subtype_val.sub continuous_const))
        (fun t => mul_nonneg zero_le_one (sub_nonneg.mpr t.property.1))).add
      ((continuousOn_duhamel p zero_le_one hT hs).comp_continuous continuous_subtype_val
        fun t => t.property))⟩

private lemma var_contraction (p : Model) (hT : 0 ≤ T) (u : X)
    {A : ℝ → X →L[ℝ] X} {b : ℝ → X}
    (hA : ContinuousOn A (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hL : 0 < L) (ha : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ L) :
    ContractingWith (1/2:ℝ≥0) (varStep p hT L u A b hA hb) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro y z
  rw [ContinuousMap.dist_le (by positivity)]
  intro t
  have hi := var_integrable (p := p)
    ((hA.clm_apply (liftVar_cont hT L y).continuousOn).add hb) t.property
  have hj := var_integrable (p := p)
    ((hA.clm_apply (liftVar_cont hT L z).continuousOn).add hb) t.property
  rw [dist_eq_norm]
  dsimp only [varStep,ContinuousMap.coe_mk]
  rw [← smul_sub,add_sub_add_left_eq_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  refine var_integral hL dist_nonneg t.property.1 hi hj ?_
  intro s hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans t.property.2⟩
  have hts := mul_nonneg zero_le_one (sub_nonneg.mpr hs.2)
  rw [← heatCLM_eq_heat p _ hts,← heatCLM_eq_heat p _ hts,← map_sub,heatCLM_eq_heat,
    add_sub_add_right_eq_sub,← map_sub]
  refine (norm_heat_le p hts _).trans (((A s).le_of_opNorm_le (ha _ hs') _).trans ?_)
  unfold liftVar
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((ContinuousMap.dist_le dist_nonneg).mp le_rfl _) (Real.exp_pos _).le) hL.le

lemma variation_compact (p : Model) (n : ℕ) (hT : 0 ≤ T) {u : X}
    {A : ℝ → X →L[ℝ] X} {b : ℝ → X}
    (hu : proj n u = u) (hA : ContinuousOn A (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, ∀ y, proj n (A t y + b t) = A t y + b t) :
    ∃ P : ℝ → X, mild p n 1 0 (Icc 0 T) u (fun t => A t (P t) + b t) P := by
  have : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,left_mem_Icc.mpr hT⟩⟩
  have : CompactSpace (Icc (0:ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let L := max M 1
  have hL : 0 < L := one_pos.trans_le (le_max_right _ _)
  have hc := var_contraction p hT u hA hb hL fun t ht => (hM t ht).trans (le_max_left _ _)
  obtain ⟨y,hy,_,_⟩ := hc.exists_fixedPoint 0 (edist_ne_top _ _)
  let P := liftVar hT L y
  let f := fun t => A t (P t) + b t
  have hf : ContinuousOn f (Icc 0 T) := (hA.clm_apply (liftVar_cont hT L y).continuousOn).add hb
  have heq : ∀ t ∈ Icc 0 T, P t = heat p (1*(t-0)) u +
      ∫ s in (0:ℝ)..t, heat p (1*(t-s)) (f s) := by
    intro t ht
    have h := congrArg (fun z : C(Icc 0 T,X) => z ⟨t,ht⟩) hy
    have ht' : Set.projIcc 0 T hT t = ⟨t,ht⟩ := Set.projIcc_of_mem hT ht
    change Real.exp (2*L*t) • y (Set.projIcc 0 T hT t) = _
    rw [ht',← h]
    dsimp only [varStep,ContinuousMap.coe_mk]
    rw [smul_smul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_smul]
  refine ⟨P,?_,(liftVar_cont hT L y).continuousOn,?_⟩
  · simpa [heat_zero] using heq 0 (left_mem_Icc.mpr hT)
  intro t ht
  have hi := var_integrable (p := p) hf ht
  refine ⟨?_,hi,heq _ ht⟩
  rw [heq t ht,← projCLM_eq_proj,map_add,projCLM_eq_proj,projCLM_eq_proj,
    ← heat_proj_comm p n (mul_nonneg zero_le_one (sub_nonneg.mpr ht.1)),hu]
  congr 1
  rw [← projCLM_eq_proj,← (projCLM n).intervalIntegral_comp_comm hi]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
  rw [uIoc_of_le ht.1] at hr
  rw [projCLM_eq_proj,← heat_proj_comm p n (mul_nonneg zero_le_one (sub_nonneg.mpr hr.2))]
  exact congrArg (heat p _) (hp r ⟨hr.1.le,hr.2.trans ht.2⟩ _)

end FoldExit.Incoming
