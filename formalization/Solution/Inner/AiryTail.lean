module

public import Solution.Inner.TailMajorant

public section

/-! # Uniform polynomial bound for the integrated Airy correction -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {k ν₀ c m d b χ K e a s t y : ℝ}

lemma Band.z_left (u : Band k ν₀ c m d b χ K) (ht : t ≤ -64) :
    |zFun k ν₀ c m d b χ t| ≤ leftCost K*t^2 := by
  let f := scalarIntegrand k ν₀ c m d b χ
  let Y := yFun k ν₀
  let R := leftCost K
  have hp := leftCost_pos u.pos
  have hy : 0 < Y t := yFun_pos u.kpos u.npos (u.before (by linarith only [ht]))
  rw [zFun,abs_div,abs_of_pos (sq_pos_of_pos hy),div_le_iff₀ (sq_pos_of_pos hy)]
  refine tail_majorant (g := fun s => R*s^2*Y s^2)
    (tendsto_integral_Iic_zero (f := f) tendsto_id)
    (fun s _ => mul_nonneg (mul_nonneg hp.le (sq_nonneg _)) (sq_nonneg _)) ?_
  intro s hs
  have hx := hs.trans ht
  have hz := u.before (s := s) (by linarith only [hx])
  have h₁ := hasDerivAt_integral_Iic
    (scalarIntegrand_continuousOn (c := c) (mixed := m) (aPsi := d) (pval := b)
      (χ := χ) u.kpos u.npos)
    (fun y h => scalarIntegrand_integrableOn_Iic u.kpos u.npos h) hz
  have h₂ := (((hasDerivAt_id' s).pow 2).const_mul R).mul (band_y_deriv u.kpos u.npos hz)
  refine ⟨_,_,h₁,h₂,?_⟩
  have h₃ := u.force_left (t := -s) (by linarith only [hx])
  rw [neg_neg,neg_sq] at h₃
  have h₄ := u.damping hx
  have h₅ : s^2 ≤ 2*s+s^2*(-2*k*wFun k ν₀ s) := by
    nlinarith only [mul_le_mul_of_nonneg_left h₄ (sq_nonneg s),
      mul_nonneg_of_nonpos_of_nonpos (show s ≤ 0 by linarith only [hx])
        (show s+1 ≤ 0 by linarith only [hx])]
  change |Y s^2 * rFun k ν₀ c m d b χ s| ≤ _
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)).trans ?_
  have h₆ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₅ hp.le) (sq_nonneg (Y s))
  dsimp only [Y,R] at h₆ ⊢
  simp only [Pi.pow_apply]
  push_cast
  linarith only [h₆]

end FoldExit.Inner
