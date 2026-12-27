module

public import Solution.Incoming.LinearLower

public section

/-! # The finite part for a simple pole in a heat equation

Subtract the scalar primitive before sending the upper limit to contact.
This avoids assuming that the residue has a Laplacian in X. A single
additional spatial derivative gives the integrable exponent −1/2.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

private lemma inv_sqrt_integrable {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun s => (Real.sqrt (T-s))⁻¹) (Ioc 0 T) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := T)
    (r := -(1/2:ℝ)) (by norm_num)).comp_sub_left T
  rw [sub_zero,sub_self] at h
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp h.symm).congr_fun
    (fun s hs => ?_) measurableSet_Ioc
  dsimp only
  rw [Real.rpow_neg (sub_nonneg.mpr hs.2),Real.sqrt_eq_rpow]

private lemma pole_bound (p : Model) {q : X}
    (hq : Summable fun j : ℕ => FoldExit.q p j * (q j)^2)
    {T t s : ℝ} (hst : s ≤ t) (ht : t < T) (v : X) :
    ‖heat p (t-s) v + (T-s)⁻¹ • q‖ ≤
      ‖v + (T-s)⁻¹ • q‖ +
      (Real.sqrt (T-s))⁻¹ * Real.sqrt (∑' j, FoldExit.q p j * (q j)^2) := by
  have h := sub_nonneg.mpr hst
  have hr := sub_pos.mpr (hst.trans_lt ht)
  have heq : heat p (t-s) v + (T-s)⁻¹ • q =
      heat p (t-s) (v + (T-s)⁻¹ • q) - (T-s)⁻¹ • (heat p (t-s) q - q) := by
    simp only [← heatCLM_eq_heat p (t-s) h,map_add,map_smul,smul_sub]
    abel
  rw [heq]
  refine (norm_sub_le _ _).trans (add_le_add (norm_heat_le p h _) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  refine (mul_le_mul_of_nonneg_left (norm_heat_sub_self_of_X2 hq h) (by positivity)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right ht.le s))
    (inv_nonneg.mpr hr.le)).trans_eq ?_
  have hr' := Real.sqrt_pos.mpr hr
  change (T-s)⁻¹ * Real.sqrt (T-s) = (Real.sqrt (T-s))⁻¹
  field_simp
  exact Real.sq_sqrt hr.le

private lemma pole_primitive {t T : ℝ} (ht : t ∈ Ico 0 T) (q : X) :
    IntervalIntegrable (fun s : ℝ => (T-s)⁻¹ • q) volume 0 t ∧
    (∫ s in (0:ℝ)..t, (T-s)⁻¹ • q) = (Real.log T - Real.log (T-t)) • q := by
  have hp : ∀ s ∈ Icc 0 t, 0 < T-s := fun _ hs => sub_pos.mpr (hs.2.trans_lt ht.2)
  have hc : ContinuousOn (fun s => (T-s)⁻¹) (Icc 0 t) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun s hs => (hp s hs).ne'
  refine ⟨(hc.smul continuousOn_const).intervalIntegrable_of_Icc ht.1,?_⟩
  have h : (∫ s in (0:ℝ)..t, (T-s)⁻¹) = -Real.log (T-t) - -Real.log (T-0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -Real.log (T-s))
    · intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact (((hasDerivAt_id' s).const_sub T).log (hp s hs).ne').neg.congr_deriv (by ring)
    exact hc.intervalIntegrable_of_Icc ht.1
  rw [intervalIntegral.integral_smul_const,h,sub_zero,neg_sub_neg]

private def poleKernel (p : Model) (T : ℝ) (q : X) (f : ℝ → X) (t s : ℝ) :=
  heat p (t-s) (f s) + (T-s)⁻¹ • q

private lemma pole_integral_limit {p : Model} {T : ℝ} {q : X} {f : ℝ → X} (hT : 0 < T)
    (hq : Summable fun j : ℕ => FoldExit.q p j * (q j)^2)
    (hreg : IntegrableOn (fun s => f s + (T-s)⁻¹ • q) (Ioc 0 T))
    (hi : ∀ t ∈ Ico 0 T, IntervalIntegrable (fun s => heat p (t-s) (f s)) volume 0 t) :
    Tendsto (fun t => ∫ s in (0:ℝ)..t, poleKernel p T q f t s) (𝓝[<] T)
      (𝓝 (∫ s in (0:ℝ)..T, poleKernel p T q f T s)) := by
  let K := poleKernel p T q f
  let H := fun t => (Ioc 0 t).indicator (K t)
  have hI : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hT
  have heq : (fun t => ∫ s in Ioc 0 T, H t s) =ᶠ[𝓝[<] T]
      (fun t => ∫ s in (0:ℝ)..t, K t s) := by
    filter_upwards [hI] with t ht
    dsimp only [H]
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Ioc,max_self,min_eq_left ht.2.le,intervalIntegral.integral_of_le ht.1.le]
  rw [intervalIntegral.integral_of_le hT.le]
  refine Tendsto.congr' heq ?_
  let A := Real.sqrt (∑' j, FoldExit.q p j * (q j)^2)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => ‖f s + (T-s)⁻¹ • q‖ + (Real.sqrt (T-s))⁻¹ * A) ?_ ?_ ?_ ?_
  · filter_upwards [hI] with t ht
    change AEStronglyMeasurable ((Ioc 0 t).indicator (K t)) (volume.restrict (Ioc 0 T))
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,Ioc_inter_Ioc,max_self,min_eq_left ht.2.le]
    have ht' := Ioo_subset_Ico_self ht
    have hi' := (hi t ht').add (pole_primitive ht' q).1
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hi').aestronglyMeasurable
  · filter_upwards [hI] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    by_cases hst : s ∈ Ioc 0 t
    · simp only [H,indicator_of_mem hst]
      exact pole_bound p hq hst.2 ht.2 (f s)
    · simp only [H,indicator_of_notMem hst,norm_zero]
      exact add_nonneg (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
  · exact hreg.norm.add ((inv_sqrt_integrable hT).mul_const A)
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have ht : Tendsto (fun t : ℝ => t-s) (𝓝[<] T) (𝓝 (T-s)) :=
      (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    have hc := (continuousOn_heat p (f s)).continuousAt (Ici_mem_nhds (sub_pos.mpr hs.2))
    have hlim : Tendsto (fun t => K t s) (𝓝[<] T) (𝓝 (K T s)) :=
      (hc.tendsto.comp ht).add_const _
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
    exact (indicator_of_mem (show s ∈ Ioc 0 t from ⟨hs.1,ht.1.le⟩) (K t)).symm

theorem logarithmic_limit {p : Model} {n : ℕ} {T : ℝ} {q y₀ : X} {y f : ℝ → X}
    (hT : 0 < T) (hq : Summable fun j : ℕ => FoldExit.q p j * (q j)^2)
    (hm : mild p n 1 0 (Ico 0 T) y₀ f y)
    (hreg : IntegrableOn (fun s => f s + (T-s)⁻¹ • q) (Ioc 0 T)) :
    ∃ yStar : X, Tendsto (fun d => y (T-d) - Real.log d • q) (𝓝[>] 0) (𝓝 yStar) := by
  have hi : ∀ t ∈ Ico 0 T, IntervalIntegrable (fun s => heat p (t-s) (f s)) volume 0 t := by
    intro t ht
    simpa only [one_mul] using (hm.2.2 t ht).2.1
  have hint := pole_integral_limit hT hq hreg hi
  have hheat := (continuousOn_heat p y₀).continuousAt (Ici_mem_nhds hT)
  have h := ((hheat.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T))).add hint).sub_const
    (Real.log T • q)
  have ht : Tendsto (fun d => T-d) (𝓝[>] 0) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hlim : Tendsto (fun d : ℝ => T-d) (𝓝[>] 0) (𝓝 (T-0)) :=
        (continuousAt_const.sub continuousAt_id :
          ContinuousAt (fun d => T-d) 0).tendsto.mono_left nhdsWithin_le_nhds
      rwa [sub_zero] at hlim
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact sub_lt_self T hd
  refine ⟨_,(h.comp ht).congr' ?_⟩
  filter_upwards [ht.eventually (Ioo_mem_nhdsLT hT)] with d hd
  have htt := Ioo_subset_Ico_self hd
  have heq := (hm.2.2 _ htt).2.2
  simp only [one_mul,sub_zero] at heq
  dsimp only [Function.comp_apply,poleKernel]
  obtain ⟨hpi,hp⟩ := pole_primitive htt q
  rw [heq,intervalIntegral.integral_add (hi _ htt) hpi,hp,sub_sub_cancel,sub_smul]
  abel

end FoldExit.Incoming
