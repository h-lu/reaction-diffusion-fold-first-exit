module

public import Solution.Incoming.LagSlow

public section

/-! # Exact mild equation for the normalized slow displacement -/

noncomputable section
open Set Filter MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

/-- In physical time the scaling by ε cancels the Jacobian of the
slow integral. This identity holds also for nonsmooth initial data. -/
theorem scaled_displacement {p : Model} {n : ℕ} {e t : ℝ} {w : X}
    {u v f g : ℝ → X} (he : 0 < e) (ht : 0 ≤ t)
    (hu : mild p n e 0 (Icc 0 t) w (fun x => e • f x) u)
    (hv : mild p n 1 0 (Icc 0 (e*t)) w g v) :
    let k := fun x => heat p (e*t-e*x) (f x - g (e*x))
    IntervalIntegrable k volume 0 t ∧
    e⁻¹ • (u t - v (e*t)) = ∫ x in (0:ℝ)..t, k x := by
  intro k
  obtain ⟨_,hfi,hfu⟩ := hu.2.2 t (right_mem_Icc.mpr ht)
  obtain ⟨_,hgi,hgv⟩ := hv.2.2 (e*t) (right_mem_Icc.mpr (mul_nonneg he.le ht))
  let a := fun x => heat p (e*(t-x)) (e • f x)
  let b := fun x => heat p (1*(e*t-x)) (g x)
  have ha : IntervalIntegrable a volume 0 t := hfi
  have hb : IntervalIntegrable b volume (e*0) (e*t) := by rw [mul_zero]; exact hgi
  have hb' := hb.comp_mul_left (c := e)
  rw [mul_div_cancel_left₀ _ he.ne',mul_div_cancel_left₀ _ he.ne'] at hb'
  have hbi : IntervalIntegrable (fun x => e • b (e*x)) volume 0 t := hb'.smul e
  have hk : IntervalIntegrable (fun x => e⁻¹ • (a x - e • b (e*x))) volume 0 t :=
    (ha.sub (hb'.smul e)).smul e⁻¹
  have hke : ∀ x ∈ uIoc 0 t, e⁻¹ • (a x - e • b (e*x)) = k x := by
    rw [uIoc_of_le ht]
    intro x hx
    have h := mul_nonneg he.le (sub_nonneg.mpr hx.2)
    dsimp only [a,b,k]
    rw [one_mul,← mul_sub,← heatCLM_eq_heat p _ h,← heatCLM_eq_heat p _ h,
      ← heatCLM_eq_heat p _ h,map_smul,← smul_sub,inv_smul_smul₀ he.ne',map_sub]
  refine ⟨hk.congr hke,?_⟩
  have hchange : (∫ x in (0:ℝ)..t, e • b (e*x)) = ∫ x in (0:ℝ)..e*t, b x := by
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_mul_left b he.ne',
      smul_smul,mul_inv_cancel₀ he.ne',one_smul,mul_zero]
  change u t = heat p (e*(t-0)) w + ∫ x in (0:ℝ)..t, a x at hfu
  change v (e*t) = heat p (1*(e*t-0)) w + ∫ x in (0:ℝ)..e*t, b x at hgv
  rw [← intervalIntegral.integral_congr_ae (ae_of_all _ hke),
    intervalIntegral.integral_smul,intervalIntegral.integral_sub ha hbi,hchange,
    hfu,hgv,sub_zero,sub_zero,one_mul,add_sub_add_left_eq_sub]

end FoldExit.Incoming
