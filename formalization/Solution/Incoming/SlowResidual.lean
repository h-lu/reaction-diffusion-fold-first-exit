module

public import Solution.Incoming.OuterDecay

public section

/-! # The projected slow residual in the energy norm -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {u v : X} {n : ℕ} {e N : ℝ}

lemma energy_multiplier (hL : 0 < p.L) {y : X} {f : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hc : ContinuousOn f (domK p)) (hb : ∀ x ∈ domK p, |f x| ≤ M) :
    spatial p 0 (bundle (analysis p fun x => f x * value p y x)) ≤ M * spatial p 0 y := by
  by_cases hm : Memℓp (analysis p fun x => f x * value p y x) 2
  · refine energy_domination hL hM fun x hx => ?_
    rw [value_analysis_eq (w := fun x => f x * value p y x) hL (hc.mul (continuous_value hL y).continuousOn) hm x hx,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb x hx) (abs_nonneg _)
  rw [bundle,dite_eq_right hm,← coefficients_norm,map_zero,norm_zero,← coefficients_norm]
  exact mul_nonneg hM (norm_nonneg _)

lemma slow_linear_energy (ip : IncomingParams p) (n : ℕ)
    (hu : ‖u‖ < ip.R_inc) (hv : ‖v‖ < ip.R_inc) (y : X) :
    spatial p 0 (fderiv ℝ (fun w => G p n 0 w v) u y) ≤ ip.M_d1g * spatial p 0 y := by
  have hs := ip.hsafe_ball 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ hu hv
  have hL := ip.rp.fc.fb.hL
  rw [fderiv_G_u hL n hs]
  let f := fun x => fderiv ℝ p.g (value p u x,value p v x,0) (1,0,0)
  have hc : ContinuousOn f (domK p) := by
    intro x _
    have hd := (ip.hd1g_cd _ (value_in_range ip hu x) _ (value_in_range ip hv x)).continuousAt
    exact (hd.comp (f := fun s => (value p u s,value p v s,0))
      ((continuous_value hL u).continuousAt.prodMk
        ((continuous_value hL v).continuousAt.prodMk continuousAt_const))).continuousWithinAt
  exact (energy_project p n _).trans ((energy_Q p _).trans
    (energy_multiplier hL ip.hM_d1g_nn hc fun x _ =>
      ip.hd1g_0 _ (value_in_range ip hu x) _ (value_in_range ip hv x)))

private lemma slow_rearrange (L : X →L[ℝ] X) (a b c d : X) (e : ℝ) :
    a-e • (L c+d) = a-(L b+e • d) + L (b-e • c) := by
  rw [map_sub,map_smul,smul_add]
  abel

lemma RootField.slow_residual (h : RootField ip n v) (A : OperatorWindow ip)
    (he : 0 < e) (he' : e < ip.R_inc) (hu : ‖u‖ < ip.R_inc)
    (hN : max e ‖u-(buildChart ip.rp.fc n).lower v‖ ≤ N) :
    spatial p 0 (departure ip n e u v - e • incomingK ip.rp.fc n v) ≤
      A.Gbound*N^2 + ip.M_d1g * spatial p 0 (outerError ip n e u v) := by
  let U := (buildChart ip.rp.fc n).lower v
  let L := fderiv ℝ (fun y => G p n 0 y v) U
  have ht := reaction_remainder (A.slow n) A.hG.le (show |e| < ip.R_inc by
    rwa [abs_of_pos he]) hu h.graph h.small
  rw [abs_of_pos he] at ht
  change spatial p 0 (departure ip n e u v -
    e • (L (incomingR ip.rp.fc n v) + G₁ p n U v)) ≤ _
  rw [slow_rearrange L _ (u-U)]
  exact (energy_triangle p _ _).trans (add_le_add
    ((energy_le _ _).trans (ht.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_of_le_right (norm_nonneg _)) hN 2) A.hG.le)))
    (slow_linear_energy ip n h.graph h.small _))

lemma energy_smul (p : Model) (e : ℝ) (y : X) :
    spatial p 0 (e • y) = |e| * spatial p 0 y := by
  rw [← coefficients_norm,map_smul,norm_smul,Real.norm_eq_abs,coefficients_norm]

end FoldExit.Incoming
