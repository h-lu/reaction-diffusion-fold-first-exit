module

public import Solution.SmoothGraph.CutoffSpatial

@[expose] public section

/-! # The unweighted backward solution in each nonconstant mode -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothGraph
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails MeasureTheory
variable {p : Model} {k i j n N l : ℕ} {d s t T C L A K M R e a η : ℝ}
    {w y v : X} {gp : GraphParams p}
open scoped BoundedContinuousFunction

def past (p : Model) (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (a : ℝ) (v : X) (t : ℝ) : X :=
  combCLM (Real.exp (-gp.ηmax * min t 0) • histFix p hL gp n (a,v) gp.ηmax (clampNeg t))

/-- The same cancellation of the weight as in the local invariance proof,
now recorded for arbitrary negative times, outside the smaller chart as well. -/
lemma backward_identity {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hvR : ‖v‖ < gp.R_g) {j : ℕ} (hj : j ≠ 0) {t : ℝ} (ht : t ≤ 0) :
    let η := gp.ηmax
    let w := histFix p hL gp n (a, v) η
    let u := fun r => flat (Real.exp (-η * min r 0) * (w (clampNeg r)).1) +
      Real.exp (-η * min r 0) • (w (clampNeg r)).2
    (Real.exp (-η * min t 0) • (w (clampNeg t)).2) j =
      -((μ p j)⁻¹ * proj n v j) +
      ∫ τ in Ici (0 : ℝ), Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j := by
  intro η w u
  have hη := hηmax_mem gp
  have hη0 : 0 < η := lt_of_lt_of_le gp.hη₀_pos hη.1
  have hη1 : η < μ p 1 := by linarith [gp.hηmax_eq, mu_pos hL one_pos]
  let f : Hist X := compHistP η η (histNonlin p gp n) (w, (a, v))
  have ht' := congrArg (fun x : Hist (ℝ × X) => (x ⟨t, mem_Iic.mpr ht⟩).2)
    (histFix_eq hL gp n (q := (a, v)) hvR hη)
  rw [min_eq_left ht, show clampNeg t = ⟨t, mem_Iic.mpr ht⟩ from Subtype.ext (min_eq_left ht), ht',
    FunLike.coe_add, Pi.add_apply, Prod.snd_add, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.coeFn_add, Pi.add_apply, lpInit_apply, lpOp_apply_snd]; dsimp only
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_neg, Pi.neg_apply, invLapQ_apply,
    ite_eq_right hj, mul_add, ← mul_assoc, ← Real.exp_add, show -η * t + η * t = 0 by ring,
    Real.exp_zero, one_mul]
  refine congrArg (-((μ p j)⁻¹ * proj n v j) + ·) ?_
  have hker_int := lpOp_kernel_integrable hη1 f ⟨t, mem_Iic.mpr ht⟩
  change Real.exp (-η * t) * (coordCLM j) (∫ τ in Ici (0 : ℝ), _) = _
  rw [← ContinuousLinearMap.integral_comp_comm (coordCLM j) hker_int, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun τ hτ => ?_
  have hτ0 : 0 ≤ τ := mem_Ici.mp hτ
  have hf_s : f (clampNeg (t - τ)) = Real.exp (η * (t - τ)) • cutoffNonlin p gp.R_g n (u (t - τ), v) := by
    have h1 := compHistP_histNonlin_eval gp n (α := η) (β := η) hη0.le w (q := (a, v)) hvR (clampNeg (t - τ))
    rw [h1, clampNeg_val_of_nonpos (by linarith)]
    simp only [histNonlin, combCLM_apply, u, min_eq_left (by linarith : t - τ ≤ 0)]
    rfl
  rw [coordCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, heat_apply p τ hτ0, Q_apply,
    ite_eq_right hj, hf_s, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  calc Real.exp (-η * t) * (Real.exp (η * τ) * (Real.exp (-μ p j * τ) * (Real.exp (η * (t - τ)) *
          cutoffNonlin p gp.R_g n (u (t - τ), v) j)))
      = (Real.exp (-η * t) * Real.exp (η * τ) * Real.exp (η * (t - τ))) *
          (Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j) := by ring
    _ = Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j := by
        rw [← Real.exp_add, ← Real.exp_add, show -η * t + η * τ + η * (t - τ) = 0 by ring,
          Real.exp_zero, one_mul]



lemma past_mode (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (a : ℝ)
    (hv : ‖v‖ < gp.R_g) (hj : j ≠ 0) (ht : t ≤ 0) :
    past p hL gp n a v t j = -((μ p j)⁻¹ * proj n v j) +
      ∫ τ in Ici (0:ℝ), Real.exp (-μ p j * τ) *
        cutoffNonlin p gp.R_g n (past p hL gp n a v (t-τ),v) j := by
  rw [past,combCLM_apply,lp.coeFn_add,Pi.add_apply,flat_apply,ite_eq_right hj,zero_add,Prod.smul_snd]
  exact backward_identity hL gp n a hv hj ht

lemma coordinate_bound (h : Sob p k w C) (j : ℕ) :
    |w j| ≤ C / Real.sqrt (q p j ^ k) := by
  have hq := pow_pos (q_pos p j) k
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hq),mul_comm]
  have hh := (lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
    (lift p (j+1) k w) j).trans (lift_bound h _)
  rwa [lift_apply,multiplier,ite_eq_left (Nat.lt_succ_self _),Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hh

lemma backward_integral {f : ℝ → ℝ} (hc : 0 < C) (h : ∀ τ ≥ 0, |f τ| ≤ K) :
    |∫ τ in Ici (0:ℝ), Real.exp (-C * τ) * f τ| ≤ C⁻¹ * K := by
  have hi : IntegrableOn (fun τ : ℝ => Real.exp (-C * τ)) (Ici 0) :=
    (integrableOn_exp_mul_Ioi (a := -C) (neg_lt_zero.mpr hc) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have he : ∫ τ in Ici (0:ℝ), Real.exp (-C * τ) * K = C⁻¹ * K := by
    rw [integral_mul_const,integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (a := -C) (neg_lt_zero.mpr hc) 0]
    simp
  rw [← Real.norm_eq_abs,← he]
  apply norm_integral_le_of_norm_le (hi.mul_const K)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (h τ hτ) (Real.exp_pos _).le

end FoldExit.SmoothGraph
