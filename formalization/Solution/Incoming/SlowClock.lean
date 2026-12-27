module

public import Solution.Incoming.SlowResidual

public section

/-! # Rescaling a mild solution and subtracting the reduced path -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {n : ℕ} {e T : ℝ} {a : X} {u v f g : ℝ → X}

lemma on_slow_clock (he : 0 < e)
    (hm : mild p n e 0 (Icc 0 (T/e)) a (fun t => e • f t) u) :
    mild p n 1 0 (Icc 0 T) a (fun t => f (t/e)) (fun t => u (t/e)) := by
  have hs : MapsTo (fun t => t/e) (Icc 0 T) (Icc 0 (T/e)) :=
    fun _ ht => ⟨div_nonneg ht.1 he.le,div_le_div_of_nonneg_right ht.2 he.le⟩
  refine ⟨by simpa using hm.1,hm.2.1.comp (by fun_prop) hs,?_⟩
  intro t ht
  obtain ⟨hp,hi,heq⟩ := hm.2.2 (t/e) (hs ht)
  let k := fun r => heat p (e*(t/e-r)) (e • f r)
  have hk : IntervalIntegrable k volume 0 (t/e) := hi
  have hc := hk.comp_mul_right (c := e⁻¹)
  rw [zero_div,div_inv_eq_mul,div_mul_cancel₀ _ he.ne'] at hc
  have hi' : IntervalIntegrable (fun r => e⁻¹ • k (r/e)) volume 0 t :=
    by simp only [div_eq_mul_inv]; exact hc.smul e⁻¹
  have hpt : ∀ r ∈ uIcc 0 t, e⁻¹ • k (r/e) = heat p (1*(t-r)) (f (r/e)) := by
    rw [uIcc_of_le ht.1]
    intro r hr
    have hd := sub_nonneg.mpr hr.2
    rw [one_mul,show k (r/e) = heat p (t-r) (e • f (r/e)) by
      unfold k; rw [mul_sub,mul_div_cancel₀ _ he.ne',mul_div_cancel₀ _ he.ne'],
      ← heatCLM_eq_heat p _ hd,← heatCLM_eq_heat p _ hd,map_smul,inv_smul_smul₀ he.ne']
  refine ⟨hp,hi'.congr (fun r hr => hpt r (uIoc_subset_uIcc hr)),?_⟩
  change u (t/e) = heat p (e*(t/e-0)) a + ∫ r in (0:ℝ)..t/e, k r at heq
  rw [← intervalIntegral.integral_congr hpt,intervalIntegral.integral_smul,
    intervalIntegral.inv_smul_integral_comp_div k e,zero_div,one_mul,sub_zero]
  rwa [sub_zero,mul_div_cancel₀ _ he.ne'] at heq

lemma mild_scalar (c : ℝ) (hm : mild p n 1 0 (Icc 0 T) a f u) :
    mild p n 1 0 (Icc 0 T) (c • a) (fun t => c • f t) (fun t => c • u t) := by
  refine ⟨congrArg (c • ·) hm.1,hm.2.1.const_smul c,?_⟩
  intro t ht
  obtain ⟨hp,hi,heq⟩ := hm.2.2 t ht
  have hpt : ∀ r ∈ uIcc 0 t, c • heat p (1*(t-r)) (f r) = heat p (1*(t-r)) (c • f r) := by
    rw [uIcc_of_le ht.1]
    intro r hr
    have hd := sub_nonneg.mpr hr.2
    rw [one_mul,← heatCLM_eq_heat p _ hd,← heatCLM_eq_heat p _ hd,map_smul]
  refine ⟨by rw [← projCLM_eq_proj,map_smul,projCLM_eq_proj,hp],
    (hi.smul c).congr (fun r hr => hpt r (uIoc_subset_uIcc hr)),?_⟩
  change c • u t = _
  rw [← intervalIntegral.integral_congr hpt,intervalIntegral.integral_smul,heq,smul_add]
  have ht0 : 0 ≤ 1*(t-0) := by simpa using ht.1
  rw [← heatCLM_eq_heat p _ ht0,← heatCLM_eq_heat p _ ht0,map_smul]

lemma slow_difference (he : 0 < e)
    (hu : mild p n e 0 (Icc 0 (T/e)) a (fun t => e • f t) u)
    (hv : mild p n 1 0 (Icc 0 T) a g v) :
    mild p n 1 0 (Icc 0 T) 0 (fun t => e⁻¹ • (f (t/e) - g t))
      (fun t => e⁻¹ • (u (t/e) - v t)) := by
  simpa only [sub_self,smul_zero] using mild_scalar e⁻¹ (mild_sub (on_slow_clock he hu) hv)

end FoldExit.Incoming
