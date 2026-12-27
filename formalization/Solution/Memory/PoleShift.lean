module

public import Solution.Memory.AiryPrimitive

@[expose] public section

/-! # Exact change of the Airy time constant under a change of finite part -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F : PassageBox ip B m E}
variable {k ν₀ c d b b' χ K s t r T T' : ℝ} {α : ℝ}

lemma z_shift (hk : 0 < k) (hν : 0 < ν₀) (hs : s < delayOf k ν₀) (c α d b b' χ : ℝ) :
    zFun k ν₀ c α d b χ s - zFun k ν₀ c α d b' χ s =
      (b-b')/ν₀*deriv (wFun k ν₀) s := by
  let f := scalarIntegrand k ν₀ c α d b χ
  let g := scalarIntegrand k ν₀ c α d b' χ
  have hi : IntegrableOn f (Iic s) := scalarIntegrand_integrableOn_Iic hk hν hs
  have hj : IntegrableOn g (Iic s) := scalarIntegrand_integrableOn_Iic hk hν hs
  have ht := (primitive_zero hk hν).const_mul ((b-b')/ν₀)
  rw [mul_zero] at ht
  have hd : ∀ t ∈ Iic s, HasDerivAt (fun y => (b-b')/ν₀ * primitive k ν₀ y) (f t - g t) t := by
    intro t ht'
    refine ((primitive_deriv hk hν ((show t ≤ s from ht').trans_lt hs)).const_mul
      ((b-b')/ν₀)).congr_deriv ?_
    unfold f g scalarIntegrand rFun
    field_simp
    ring
  have hv := integral_Iic_of_hasDerivAt_of_tendsto' hd (hi.sub hj) ht
  rw [sub_zero,integral_sub hi hj,primitive] at hv
  rw [zFun,zFun,← sub_div,hv]
  have hy := yFun_pos hk hν hs
  field_simp

def datum (k ν₀ c α d b χ : ℝ) : ScalarData := ⟨k,ν₀,c,α,d,b,χ⟩

lemma pole_shift (hk : 0 < k) (hν : 0 < ν₀)
    (ht : (datum k ν₀ c α d b χ).poleLimit T)
    (ht' : (datum k ν₀ c α d b' χ).poleLimit T') :
    T-T' = -(b-b')/ν₀ := by
  have hl : Tendsto (fun s => inverseClock (datum k ν₀ c α d b χ) s -
      inverseClock (datum k ν₀ c α d b' χ) s) (𝓝[<] (delayOf k ν₀)) (𝓝 (T-T')) :=
    Filter.Tendsto.sub ht ht'
  refine tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds ?_
  have hp := div_pos standardAiry_ζ_pos (betaOf_pos hk hν)
  filter_upwards [Ioo_mem_nhdsLT hp] with s hs
  have hv : 0 < deriv (wFun k ν₀) s := by
    rw [(hasDerivAt_wFun hk hν hs.2).deriv]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hk.le (sq_nonneg _)) (mul_pos hν hs.1)
  simp only [inverseClock,datum,ScalarData.Z,ScalarData.W,add_sub_add_right_eq_sub,
    ← sub_div, neg_sub_neg]
  rw [z_shift hk hν hs.2,mul_div_cancel_right₀ _ hv.ne',neg_sub]

end FoldExit.Memory
