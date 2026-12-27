module

public import Solution.Inner.NormalResidual

public section

/-! # Coercivity in X on the zero mean subspace -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {fc : FoldChartParams p} {ip : IncomingParams p} {n : ℕ}
    {g : Chart} {s t e a b K Y M C d : ℝ} {u v w y V W : X} {z : Contact} {r : Run}

lemma lap_dissipative (ha : avg y = 0) (hl : lap p y w) :
    inner ℝ w y ≤ -μ p 1 * ‖y‖^2 := by
  have hs : inner ℝ (w + μ p 1 • y) y ≤ 0 := by
    rw [lp.inner_eq_tsum]
    apply tsum_nonpos
    intro j
    change y j * ((w + μ p 1 • y : X) j) ≤ 0
    rw [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hl j]
    by_cases hz : j = 0
    · change y 0 = 0 at ha
      simp [hz,ha]
    have hh := mu_mono p (Nat.one_le_iff_ne_zero.mpr hz)
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg (y j))]
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hs
  linarith only [hs]

lemma normal_energy (ha : avg y = 0) (hl : lap p y (u-v))
    (hv : ‖v‖ ≤ μ p 1/2 * ‖y‖ + d) :
    inner ℝ u y ≤ -(μ p 1/2)*‖y‖^2 + d*‖y‖ := by
  have hs := lap_dissipative ha hl
  rw [inner_sub_left] at hs
  have hb := ((le_abs_self _).trans (abs_real_inner_le_norm v y)).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg y))
  linarith only [hs,hb]

lemma Frame.operator (h : Frame ip n z b) (u v : X) :
    let g := buildChart ip.rp.fc n
    ‖stable p n g z b u - stable p n g z b v‖ ≤ μ p 1/2 * ‖u-v‖ := by
  intro g
  let T := transOp p ip.rp.fc.fb.hL ip.rp.fc.fb.gp n b z.v
  let L := fderiv ℝ (fun x => F p n 0 x z.v) (g.U b z.v)
  have h₁ := norm_transOp_le ip.rp.fc.fb.hL ip.rp.fc.fb.gp n b
    (hist_mem.mp (domain_hist h.valid))
  have h₂ := norm_fderiv_F_u_le_graph ip.rp.fc.fb.hL ip.rp.fc.fb.gp n
    (domain_iff.mp h.valid).1 (domain_iff.mp h.valid).2
  have ho : ‖T.comp L‖ ≤ μ p 1/2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)).trans (by
        linarith only [ip.rp.fc.fb.gp.hDu_small,mu_nonneg p 1]))
  change ‖T.comp L u - T.comp L v‖ ≤ _
  rw [← map_sub]
  exact ContinuousLinearMap.le_of_opNorm_le _ ho _

end FoldExit.Inner
