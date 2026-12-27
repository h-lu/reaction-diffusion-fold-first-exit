module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.Bridge
public import Solution.Geometry.BanachScale
public import Solution.Geometry.Graph
public import Solution.Geometry.FoldBounds
public import Solution.Geometry.FoldChart
public import Solution.Geometry.Fold
public import Solution.Geometry.Reduced
public import Solution.Incoming.Elliptic
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Linear Elliptic Inverse, `O(H^{-3/2})` Derivative Bounds, `L²` Coercivity, and `ψ ∈ X²`

Rank-uniform (`n : ℕ`, including PDE `n = 0`):
- `solveLin`, `solveLin_spec`, `norm_solveLin_le`
- `fderiv_low_eq`, `fderiv_low_lip`, `fderiv_lower_lip`, `fderiv_slow_lip`, `norm_slow_taylor_rem`
- `solveStableNeg1_lip`, `solveLin_lip`, `duNeg1_lip`
- `L2_coercive_lower`
- `norm_heat_le_spatial_zero`, `spatial_zero_heat_sub_le`, `norm_heat_sub_self_of_X2`
- `psi_mem_X2` (finite-mode truncation + 2 IBPs)
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff NNReal

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

/-! ### 1. Exact inverse `solveLin` of `L(v) = Δ + D_u F(U(v), v)` on `P_n X` -/

lemma avg_deriv_graphU_a {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    avg (deriv (fun b => graphU p hL gp n b v) a) = 1 := by
  have hfl_d : DifferentiableAt ℝ (fun b => graphFluct p hL gp n b v) a :=
    ((contDiffAt_graphFluct_five hL gp n a hv).comp a (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have h1 : HasDerivAt flat (flat 1) a := Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_id a)
  have hhd : HasDerivAt (fun b => graphU p hL gp n b v) (flat 1 + deriv (fun b => graphFluct p hL gp n b v) a) a :=
    h1.add hfl_d.hasDerivAt
  rw [hhd.deriv]
  have hfl0 : avg (deriv (fun b => graphFluct p hL gp n b v) a) = 0 := by
    have h := (avgCLM.hasFDerivAt.comp_hasDerivAt a hfl_d.hasDerivAt).deriv
    have hc : (avgCLM ∘ fun b => graphFluct p hL gp n b v) = fun _ => 0 :=
      funext fun b => avg_graphFluct hL gp n b hv
    rw [hc, deriv_const] at h; exact h.symm
  change avg (flat 1) + avg (deriv (fun b => graphFluct p hL gp n b v) a) = 1
  rw [avg_flat, hfl0, add_zero]

lemma proj_deriv_graphU_a {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    proj n (deriv (fun b => graphU p hL gp n b v) a) = deriv (fun b => graphU p hL gp n b v) a := by
  have hfl_d : DifferentiableAt ℝ (fun b => graphFluct p hL gp n b v) a :=
    ((contDiffAt_graphFluct_five hL gp n a hv).comp a (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have h1 : HasDerivAt flat (flat 1) a := Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_id a)
  have hu_hd : HasDerivAt (fun b => graphU p hL gp n b v)
      (flat 1 + deriv (fun b => graphFluct p hL gp n b v) a) a := h1.add hfl_d.hasDerivAt
  have hhd : deriv (fun b => projCLM n (graphU p hL gp n b v)) a =
      projCLM n (deriv (fun b => graphU p hL gp n b v) a) := by
    rw [hu_hd.deriv]; exact ((projCLM n).hasFDerivAt.comp_hasDerivAt a hu_hd).deriv
  have heq : (fun b => projCLM n (graphU p hL gp n b v)) = fun b => graphU p hL gp n b v :=
    funext fun b => by rw [projCLM_eq_proj, proj_graphU hL gp n b hv]
  rw [heq, projCLM_eq_proj] at hhd; exact hhd.symm

lemma norm_deriv_graphU_a_le' {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    ‖deriv (fun b => graphU p hL gp n b v) a‖ ≤ 5 / 4 := by
  have hfl_d : DifferentiableAt ℝ (fun b => graphFluct p hL gp n b v) a :=
    ((contDiffAt_graphFluct_five hL gp n a hv).comp a (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have h1 : HasDerivAt flat (flat 1) a := Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_id a)
  have hhd : HasDerivAt (fun b => graphU p hL gp n b v) (flat 1 + deriv (fun b => graphFluct p hL gp n b v) a) a :=
    h1.add hfl_d.hasDerivAt
  rw [hhd.deriv]
  exact (norm_add_le _ _).trans (by rw [Spectral.norm_flat, abs_one]; linarith [norm_deriv_graphFluct_a_le hL gp n a hv])

/-- Solve `Δy + D_u F(U(v), v) y = w` on `P_n X` along the attracting branch. -/
def solveLin {p : Model} (fc : FoldChartParams p) (n : ℕ) (v w : X) : X :=
  let hL := fc.fb.hL
  let gp := fc.fb.gp
  let g := buildChart fc n
  let a := g.low v
  let u := g.U a v
  let Ua := deriv (fun b => g.U b v) a
  let Aa := deriv (fun b => speed p n g b v) a
  let z := solveStableNeg1 hL gp n a v (invQCLM p (-w))
  let σ := (avg w - avg (fderiv ℝ (fun u' => F p n 0 u' v) u z)) / Aa
  σ • Ua + z

lemma solveLin_spec {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v w : X} (hon : onLower p n (buildChart fc n) v)
    (hh : 0 < (buildChart fc n).height v) (hw : proj n w = w) :
    let g := buildChart fc n
    let y := solveLin fc n v w
    proj n y = y ∧ lap p y (w - fderiv ℝ (fun u' => F p n 0 u' v) (g.lower v) y) := by
  intro g y
  let hL := fc.fb.hL
  let gp := fc.fb.gp
  let a := g.low v
  let u := g.U a v
  let Ua := deriv (fun b => g.U b v) a
  let Aa := deriv (fun b => speed p n g b v) a
  have ha_Ac : |a| < fc.A_c := hon.2.1
  have hvV : ‖v‖ < fc.V_c := hon.1.2.1
  have ha0 : |a| < fc.fb.A₀ := by linarith [ha_Ac, fc.hA_eq, fc.fb.hA₀_pos]
  have hv0 : ‖v‖ < fc.fb.V₀ := by linarith [hvV, fc.hV_eq, fc.fb.hV₀_pos]
  have ha_gp : |a| < gp.A_g := lt_of_lt_of_le ha0 fc.fb.hA₀_le
  have hv_gp : ‖v‖ < gp.V_g := lt_of_lt_of_le hv0 fc.fb.hV₀_le
  have hv_R : ‖v‖ < gp.R_g := lt_of_lt_of_le hv_gp gp.hV_le_R
  have hAa_neg : Aa < 0 := (hon.2.2.2.2.2.2 hh).2.2
  have hmw : proj n (-w) = -w := by rw [← projCLM_eq_proj, map_neg, projCLM_eq_proj, hw]
  obtain ⟨hz_p, _, hz_lap⟩ := solveStableNeg1_invQ hL gp n ha_gp hv_gp hmw
  set z := solveStableNeg1 hL gp n a v (invQCLM p (-w))
  set Fu := fderiv ℝ (fun u' => F p n 0 u' v) u
  set σ := (avg w - avg (Fu z)) / Aa
  have hUa_p : proj n Ua = Ua := proj_deriv_graphU_a hL gp n a hv_R
  have hlap_Ua := lap_deriv_graphU_a hL gp n g rfl ha_gp hv_gp hon.2.2.1
  have hy_eq : y = σ • Ua + z := rfl
  refine ⟨?_, ?_⟩
  · rw [hy_eq, ← projCLM_eq_proj, map_add, map_smul, projCLM_eq_proj, projCLM_eq_proj, hUa_p, hz_p]
  · intro j
    have h1 := hz_lap j
    have h2 : Aa * Ua j - Fu Ua j = -μ p j * Ua j := hlap_Ua j
    have havg_term : avg (-w + Fu z) = -(σ * Aa) := by
      change avgCLM (-w + Fu z) = _
      rw [map_add, map_neg]
      change -avg w + avg (Fu z) = _
      dsimp only [σ]; field_simp [hAa_neg.ne]; ring
    have h1' : w j - Fu z j - (σ * Aa) * Ua j = -μ p j * z j := by
      have hUa_d : deriv (fun b => graphU p hL gp n b v) a = Ua := rfl
      have hFu_d : fderiv ℝ (fun u' => F p n 0 u' v) (graphU p hL gp n a v) z = Fu z := rfl
      change (-( (-w + Fu z) - avg (-w + Fu z) • deriv (fun b => graphU p hL gp n b v) a)) j = -μ p j * z j at h1
      rw [havg_term, hUa_d] at h1
      simp only [lp.coeFn_neg, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
        Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      linarith only [h1]
    have hFu_y : Fu y j = σ * Fu Ua j + Fu z j := by
      have : Fu y = σ • Fu Ua + Fu z := by rw [hy_eq, map_add, map_smul]
      have hj := congrArg (fun x : X => x j) this
      rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hj
      exact hj
    have h2' := congrArg (σ * ·) h2
    change w j - Fu y j = -μ p j * (σ • Ua + z) j
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [h1', h2', hFu_y]

lemma norm_solveLin_le {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v w : X} (hon : onLower p n (buildChart fc n) v)
    (hh : 0 < (buildChart fc n).height v) :
    let C_s := 2 * (1 + (9 / 4) * (μ p 1)⁻¹)
    let c_A := (5 / 12 : ℝ) * Real.sqrt (4 / 11)
    ‖solveLin fc n v w‖ ≤
      ((5 / 4 : ℝ) * (1 + fc.fb.gp.C₁ * fc.fb.gp.R_g * C_s) / c_A +
        C_s * Real.sqrt ((buildChart fc n).height v)) /
        Real.sqrt ((buildChart fc n).height v) * ‖w‖ := by
  intro C_s c_A
  let hL := fc.fb.hL
  let gp := fc.fb.gp
  let g := buildChart fc n
  let a := g.low v
  let u := g.U a v
  let Ua := deriv (fun b => g.U b v) a
  let Aa := deriv (fun b => speed p n g b v) a
  have ha_Ac : |a| < fc.A_c := hon.2.1
  have hvV : ‖v‖ < fc.V_c := hon.1.2.1
  have ha0 : |a| < fc.fb.A₀ := by linarith [ha_Ac, fc.hA_eq, fc.fb.hA₀_pos]
  have hv0 : ‖v‖ < fc.fb.V₀ := by linarith [hvV, fc.hV_eq, fc.fb.hV₀_pos]
  have ha_gp : |a| < gp.A_g := lt_of_lt_of_le ha0 fc.fb.hA₀_le
  have hv_gp : ‖v‖ < gp.V_g := lt_of_lt_of_le hv0 fc.fb.hV₀_le
  have hv_R : ‖v‖ < gp.R_g := lt_of_lt_of_le hv_gp gp.hV_le_R
  have hsqrt_pos : 0 < Real.sqrt (g.height v) := Real.sqrt_pos.mpr hh
  have hcA_pos : 0 < c_A := by positivity
  have hC_s_pos : 0 < C_s := by have := mu_pos hL one_pos; positivity
  have hC₁_pos : 0 < gp.C₁ := gp.hC₁_pos
  have hR_pos : 0 < gp.R_g := gp.hR_pos
  have hAa_lo : c_A * Real.sqrt (g.height v) ≤ -Aa := (speed_deriv_a_lower_bounds fc n hon).1
  have hAa_pos : 0 < -Aa := lt_of_lt_of_le (mul_pos hcA_pos hsqrt_pos) hAa_lo
  have hUa_bd : ‖Ua‖ ≤ 5 / 4 := norm_deriv_graphU_a_le' hL gp n a hv_R
  set z := solveStableNeg1 hL gp n a v (invQCLM p (-w))
  have hz_bd : ‖z‖ ≤ C_s * ‖w‖ := by
    refine (solveStableNeg1_bound hL gp n ha_gp hv_gp (invQCLM p (-w))).trans ?_
    exact mul_le_mul_of_nonneg_left ((norm_invQCLM_le p (-w)).trans_eq (norm_neg w)) hC_s_pos.le
  have hFu_bd : ‖fderiv ℝ (fun u' => F p n 0 u' v) u z‖ ≤ gp.C₁ * gp.R_g * C_s * ‖w‖ := by
    calc ‖fderiv ℝ (fun u' => F p n 0 u' v) u z‖
        ≤ ‖fderiv ℝ (fun u' => F p n 0 u' v) u‖ * ‖z‖ := (fderiv ℝ (fun u' => F p n 0 u' v) u).le_opNorm z
      _ ≤ (gp.C₁ * gp.R_g) * (C_s * ‖w‖) :=
          mul_le_mul (norm_fderiv_F_u_le_graph hL gp n ha_gp hv_gp) hz_bd (norm_nonneg z) (by positivity)
      _ = _ := by ring
  have hσ_bd : |(avg w - avg (fderiv ℝ (fun u' => F p n 0 u' v) u z)) / Aa| ≤
      (1 + gp.C₁ * gp.R_g * C_s) * ‖w‖ / (c_A * Real.sqrt (g.height v)) := by
    rw [abs_div, show |Aa| = -Aa by rw [abs_of_neg (by linarith)]]
    have hnum : |avg w - avg (fderiv ℝ (fun u' => F p n 0 u' v) u z)| ≤ (1 + gp.C₁ * gp.R_g * C_s) * ‖w‖ := by
      have h1 : |avg w| ≤ ‖w‖ := lp.norm_apply_le_norm (by simp) w 0
      have h2 : |avg (fderiv ℝ (fun u' => F p n 0 u' v) u z)| ≤ gp.C₁ * gp.R_g * C_s * ‖w‖ :=
        (lp.norm_apply_le_norm (by simp) _ 0).trans hFu_bd
      exact (abs_sub _ _).trans (by linarith)
    exact (div_le_div_of_nonneg_right hnum hAa_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hcA_pos hsqrt_pos) hAa_lo)
  dsimp only [solveLin]
  calc ‖((avg w - avg (fderiv ℝ (fun u' => F p n 0 u' v) u z)) / Aa) • Ua + z‖
      ≤ |(avg w - avg (fderiv ℝ (fun u' => F p n 0 u' v) u z)) / Aa| * ‖Ua‖ + ‖z‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ ((1 + gp.C₁ * gp.R_g * C_s) * ‖w‖ / (c_A * Real.sqrt (g.height v))) * (5 / 4) + C_s * ‖w‖ :=
        add_le_add (mul_le_mul hσ_bd hUa_bd (norm_nonneg _) (by positivity)) hz_bd
    _ = ((5 / 4 : ℝ) * (1 + gp.C₁ * gp.R_g * C_s) / c_A + C_s * Real.sqrt (g.height v)) /
          Real.sqrt (g.height v) * ‖w‖ := by
        field_simp [hcA_pos.ne', hsqrt_pos.ne']

/-! ### 2. Derivative formulas and `O(H^{-3/2})` Lipschitz bounds (eq. 4.24) -/

lemma fderiv_low_eq {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v h : X} (hon : onLower p n (buildChart fc n) v)
    (hh : 0 < (buildChart fc n).height v) (hp : proj n h = h) :
    let g := buildChart fc n
    fderiv ℝ g.low v h =
      -(fderiv ℝ (speed p n g (g.low v)) v h) / deriv (fun b => speed p n g b v) (g.low v) := by
  intro g
  set a := g.low v
  have ha_Ac : |a| < fc.A_c := hon.2.1
  have hvV : ‖v‖ < fc.V_c := hon.1.2.1
  have ha0 : |a| < fc.fb.A₀ := by linarith [ha_Ac, fc.hA_eq, fc.fb.hA₀_pos]
  have hv0 : ‖v‖ < fc.fb.V₀ := by linarith [hvV, fc.hV_eq, fc.fb.hV₀_pos]
  have hAa_neg : deriv (fun b => speed p n g b v) a < 0 := (hon.2.2.2.2.2.2 hh).2.2
  have hlow_d : DifferentiableAt ℝ g.low v := (hon.2.2.2.2.2.2 hh).2.1.differentiableAt (by norm_num)
  have hsp_cd : DifferentiableAt ℝ (fun q : ℝ × X => speed p n g q.1 q.2) (a, v) :=
    (contDiffAt_speed_five_chart fc n ha0 hv0).differentiableAt (by norm_num)
  have hcomp_d : HasDerivAt (fun t : ℝ => speed p n g (g.low (v + t • h)) (v + t • h))
      (deriv (fun b => speed p n g b v) a * fderiv ℝ g.low v h +
        fderiv ℝ (speed p n g a) v h) 0 := by
    have hline_hd : HasDerivAt (fun t : ℝ => v + t • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add v
    have hlow_t : HasDerivAt (fun t : ℝ => g.low (v + t • h)) (fderiv ℝ g.low v h) 0 := by
      have h1 : HasFDerivAt g.low (fderiv ℝ g.low v) (v + (0 : ℝ) • h) := by
        rw [zero_smul, add_zero]; exact hlow_d.hasFDerivAt
      exact h1.comp_hasDerivAt 0 hline_hd
    have hsp' : HasFDerivAt (fun q : ℝ × X => speed p n g q.1 q.2)
        (fderiv ℝ (fun q : ℝ × X => speed p n g q.1 q.2) (a, v))
        (g.low (v + (0 : ℝ) • h), v + (0 : ℝ) • h) := by
      rw [zero_smul, add_zero]; exact hsp_cd.hasFDerivAt
    have hc := hsp'.comp_hasDerivAt 0 (hlow_t.prodMk hline_hd)
    have hsplit : (fderiv ℝ g.low v h, h) = (fderiv ℝ g.low v h, (0 : X)) + ((0 : ℝ), h) := by
      ext <;> simp
    have hval : fderiv ℝ (fun q : ℝ × X => speed p n g q.1 q.2) (a, v) (fderiv ℝ g.low v h, h) =
        deriv (fun b => speed p n g b v) a * fderiv ℝ g.low v h + fderiv ℝ (speed p n g a) v h := by
      rw [hsplit, map_add]
      have h1 : fderiv ℝ (fun q : ℝ × X => speed p n g q.1 q.2) (a, v) (fderiv ℝ g.low v h, 0) =
          deriv (fun b => speed p n g b v) a * fderiv ℝ g.low v h := by
        have hp1 : HasDerivAt (fun b : ℝ => (b, v)) (1, (0 : X)) a :=
          (hasDerivAt_id a).prodMk (hasDerivAt_const a v)
        have hd1 := hsp_cd.hasFDerivAt.comp_hasDerivAt a hp1
        have hsc : (fderiv ℝ g.low v h, (0 : X)) = fderiv ℝ g.low v h • ((1 : ℝ), (0 : X)) := by
          ext <;> simp
        rw [hsc, map_smul, smul_eq_mul, mul_comm]; congr 1; exact hd1.deriv.symm
      have h2 : fderiv ℝ (fun q : ℝ × X => speed p n g q.1 q.2) (a, v) (0, h) =
          fderiv ℝ (speed p n g a) v h := by
        have hinr : HasFDerivAt (fun v' : X => (a, v')) (ContinuousLinearMap.inr ℝ ℝ X) v :=
          (hasFDerivAt_const (𝕜 := ℝ) a v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v)
        exact (congrArg (fun T : X →L[ℝ] ℝ => T h) (hsp_cd.hasFDerivAt.comp v hinr).fderiv).symm
      rw [h1, h2]
    exact hc.congr_deriv hval
  have hzero : ∀ᶠ t : ℝ in 𝓝 0, speed p n g (g.low (v + t • h)) (v + t • h) = 0 := by
    have hch : chartOK p n g ⟨0, 0, 0, 0⟩ := chartOK_buildChart fc n (by simpa using fc.hA_pos) fc.hV_pos
    have hbr : branch p n g := branch_buildChart fc n
    have hQvZ : ‖Q v‖ < fc.Z_c := hon.1.2.2
    have ha_lt_fold : a < g.fold (Q v) := (hon.2.2.2.2.2.2 hh).1
    set η := min ((g.fold (Q v) - a) / 2) ((a + fc.A_c) / 2)
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith [(abs_lt.mp ha_Ac).1])
    have ha_m : -fc.A_c < a - η := by have : η ≤ (a + fc.A_c) / 2 := min_le_right _ _; linarith
    have ha_p : a + η < g.fold (Q v) := by have : η ≤ (g.fold (Q v) - a) / 2 := min_le_left _ _; linarith
    have havg_eq : avg v = g.hgt a (Q v) :=
      (hch.2.2.2.2.2.2 v hon.1 a ha_Ac).2.1.mp hon.2.2.1
    have hanti := chart_hgt_strictAntiOn fc n hQvZ
    have hgt_m : avg v < g.hgt (a - η) (Q v) := by
      rw [havg_eq]; exact hanti ⟨ha_m.le, by linarith⟩ ⟨by linarith [(abs_lt.mp ha_Ac).1], ha_lt_fold.le⟩ (by linarith)
    have hgt_p : g.hgt (a + η) (Q v) < avg v := by
      rw [havg_eq]; exact hanti ⟨by linarith [(abs_lt.mp ha_Ac).1], ha_lt_fold.le⟩ ⟨by linarith, ha_p.le⟩ (by linarith)
    have hQ_c : ContinuousAt Q v := by
      have heq : (Q : X → X) = QCLM := funext fun x => (QCLM_eq_Q x).symm
      exact heq ▸ QCLM.continuous.continuousAt
    have hQp : proj n (Q v) = Q v := by
      ext j; simp only [proj_apply, Q_apply]
      by_cases hj : j = 0
      · subst hj; simp
      · by_cases hm : n = 0 ∨ j < n
        · simp [hm, hj]
        · have h0 : v j = 0 := by rw [← hon.1.1, proj_apply, ite_eq_right hm]
          simp [hm, hj, h0]
    have hfold_c : ContinuousAt (fun v' => g.fold (Q v')) v :=
      ContinuousAt.comp (g := g.fold) (f := Q)
        (hch.2.2.2.2.2.1 (Q v) hQp (by change v 0 - flat (avg v) 0 = 0; simp [avg, flat_apply]) hQvZ).2.2.1.continuousAt hQ_c
    have hfold_abs : |g.fold (Q v)| ≤ fc.fb.A₀ / 4 := chart_fold_abs_le fc n hQvZ
    have ha_m0 : |a - η| < fc.fb.A₀ := abs_lt.mpr
      ⟨by linarith [ha_m, fc.hA_eq, fc.fb.hA₀_pos], by linarith [ha_p, (abs_le.mp hfold_abs).2, fc.fb.hA₀_pos]⟩
    have ha_p0 : |a + η| < fc.fb.A₀ := abs_lt.mpr
      ⟨by linarith [ha_m, fc.hA_eq, fc.fb.hA₀_pos], by linarith [ha_p, (abs_le.mp hfold_abs).2, fc.fb.hA₀_pos]⟩
    have hc_m : ContinuousAt (fun v' => g.hgt (a - η) (Q v') - avg v') v :=
      (ContinuousAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun v' : X => (a - η, Q v'))
        (chart_hgt_contDiffAt fc n ha_m0 hQvZ).continuousAt (continuousAt_const.prodMk hQ_c)).sub avgCLM.continuous.continuousAt
    have hc_p : ContinuousAt (fun v' => avg v' - g.hgt (a + η) (Q v')) v :=
      avgCLM.continuous.continuousAt.sub
        (ContinuousAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun v' : X => (a + η, Q v'))
          (chart_hgt_contDiffAt fc n ha_p0 hQvZ).continuousAt (continuousAt_const.prodMk hQ_c))
    have hnhds : ∀ᶠ v' in 𝓝 v, proj n v' = v' → speed p n g (g.low v') v' = 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hvV),
        (continuous_norm.continuousAt.comp hQ_c).eventually (gt_mem_nhds hQvZ),
        hfold_c.eventually (lt_mem_nhds ha_p),
        hc_m.eventually (lt_mem_nhds (sub_pos.mpr hgt_m)),
        hc_p.eventually (lt_mem_nhds (sub_pos.mpr hgt_p))] with v' hv'V hv'Z hfp' hm' hp' hproj'
      have hcont_I : ContinuousOn (fun x => g.hgt x (Q v')) (Icc (a - η) (a + η)) := fun x hx =>
        (ContinuousAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun t : ℝ => (t, Q v'))
          (chart_hgt_contDiffAt fc n
            (abs_lt.mpr ⟨by linarith [ha_m, hx.1, fc.hA_eq, fc.fb.hA₀_pos],
              by linarith [hx.2, hfp', (abs_le.mp (chart_fold_abs_le fc n hv'Z)).2, fc.fb.hA₀_pos]⟩)
            hv'Z).continuousAt
          (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
      obtain ⟨a', ha'm, ha'eq⟩ := intermediate_value_Icc' (by linarith : a - η ≤ a + η) hcont_I
        ⟨show g.hgt (a + η) (Q v') ≤ avg v' by linarith, show avg v' ≤ g.hgt (a - η) (Q v') by linarith⟩
      have hfp_hi := (abs_le.mp (chart_fold_abs_le fc n hv'Z)).2
      have ha'_lt : |a'| < fc.A_c := abs_lt.mpr
        ⟨by linarith [ha_m, ha'm.1], by linarith [ha'm.2, hfp', hfp_hi, fc.hA_eq, fc.fb.hA₀_pos]⟩
      have hin' : inside n g v' := ⟨hproj', hv'V, hv'Z⟩
      have hsp' : speed p n g a' v' = 0 := ((hch.2.2.2.2.2.2 v' hin' a' ha'_lt).2.1).mpr ha'eq.symm
      rw [(hbr v' hin' a' ha'_lt (by linarith [ha'm.2, hfp']) hsp').1]; exact hsp'
    have htend : Tendsto (fun t : ℝ => v + t • h) (𝓝 0) (𝓝 v) := by
      have hc : ContinuousAt (fun t : ℝ => v + t • h) 0 := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have ht := hc.tendsto; rwa [zero_smul, add_zero] at ht
    exact (htend.eventually hnhds).mono fun t ht =>
      ht (by rw [← projCLM_eq_proj, map_add, map_smul, projCLM_eq_proj, projCLM_eq_proj, hon.1.1, hp])
  have hsum0 := (hcomp_d.congr_of_eventuallyEq (hzero.mono fun _ ht => ht.symm)).unique (hasDerivAt_const 0 (0 : ℝ))
  rw [eq_div_iff hAa_neg.ne]; linarith only [hsum0]

/-! ### 3. `L²` coercivity of `L(v) = Δ + D_u F(U(v), v)` along the attracting branch -/

def L2In (p : Model) (u v : X) : ℝ := ∑' j : ℕ, coef p u j * coef p v j

private lemma summable_coef_sq' (p : Model) (u : X) : Summable fun j : ℕ => (coef p u j) ^ 2 :=
  (summable_sq u).of_nonneg_of_le (fun _ => sq_nonneg _) fun j => by
    unfold coef; rw [div_pow, Real.sq_sqrt (q_pos p j).le]
    exact div_le_self (sq_nonneg _) (q_ge_one p j)

private lemma summable_coef_mul' (p : Model) (u v : X) :
    Summable fun j : ℕ => coef p u j * coef p v j := by
  refine ((summable_coef_sq' p u).add (summable_coef_sq' p v)).of_norm_bounded fun j => ?_
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|coef p u j| - |coef p v j|), sq_abs (coef p u j), sq_abs (coef p v j)]

private lemma L2In_add_left (p : Model) (u₁ u₂ v : X) :
    L2In p (u₁ + u₂) v = L2In p u₁ v + L2In p u₂ v := by
  have heq : (fun j => coef p (u₁ + u₂) j * coef p v j) =
      fun j => coef p u₁ j * coef p v j + coef p u₂ j * coef p v j := funext fun j => by
    unfold coef; rw [lp.coeFn_add, Pi.add_apply]; ring
  rw [L2In, heq, (summable_coef_mul' p u₁ v).tsum_add (summable_coef_mul' p u₂ v)]; rfl

private lemma L2In_smul_left (p : Model) (c : ℝ) (u v : X) :
    L2In p (c • u) v = c * L2In p u v := by
  have heq : (fun j => coef p (c • u) j * coef p v j) =
      fun j => c * (coef p u j * coef p v j) := funext fun j => by
    unfold coef; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [L2In, heq, tsum_mul_left]; rfl

private lemma L2In_comm (p : Model) (u v : X) : L2In p u v = L2In p v u :=
  tsum_congr fun _ => mul_comm _ _

private lemma L2In_add_right (p : Model) (u v₁ v₂ : X) :
    L2In p u (v₁ + v₂) = L2In p u v₁ + L2In p u v₂ := by
  rw [L2In_comm, L2In_add_left, L2In_comm p v₁ u, L2In_comm p v₂ u]

private lemma L2In_smul_right (p : Model) (c : ℝ) (u v : X) :
    L2In p u (c • v) = c * L2In p u v := by
  rw [L2In_comm, L2In_smul_left, L2In_comm]

private lemma L2In_self_eq_spatial_sq (p : Model) (u : X) :
    L2In p u u = (spatial p 0 u) ^ 2 := by
  simp only [spatial, ↓reduceIte]
  rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  exact tsum_congr fun _ => (sq _).symm

private lemma L2In_cauchy_schwarz (p : Model) (u v : X) :
    |L2In p u v| ≤ spatial p 0 u * spatial p 0 v := by
  have hq : ∀ t : ℝ, 0 ≤ L2In p u u + 2 * t * L2In p u v + t ^ 2 * L2In p v v := fun t => by
    have h := L2In_self_eq_spatial_sq p (u + t • v)
    rw [L2In_add_left, L2In_smul_left, L2In_add_right, L2In_add_right, L2In_smul_right,
      L2In_smul_right, L2In_comm p v u] at h
    nlinarith [sq_nonneg (spatial p 0 (u + t • v))]
  have hsq : (L2In p u v) ^ 2 ≤ L2In p u u * L2In p v v := by
    by_cases hv : L2In p v v = 0
    · by_contra hgt; push Not at hgt; rw [hv, mul_zero] at hgt
      have hne : L2In p u v ≠ 0 := fun h => by simp [h] at hgt
      have := hq (-(L2In p u u + 1) / (2 * L2In p u v))
      rw [hv, mul_zero, add_zero] at this
      have hc : 2 * (-(L2In p u u + 1) / (2 * L2In p u v)) * L2In p u v = -(L2In p u u + 1) := by
        field_simp [hne]
      rw [hc] at this; linarith
    · have hvp : 0 < L2In p v v :=
        lt_of_le_of_ne (by rw [L2In_self_eq_spatial_sq]; exact sq_nonneg _) (Ne.symm hv)
      have := mul_le_mul_of_nonneg_right (hq (-L2In p u v / L2In p v v)) hvp.le
      have hc : (L2In p u u + 2 * (-L2In p u v / L2In p v v) * L2In p u v +
          (-L2In p u v / L2In p v v) ^ 2 * L2In p v v) * L2In p v v =
          L2In p u u * L2In p v v - (L2In p u v) ^ 2 := by field_simp [hv]; ring
      rw [zero_mul, hc] at this; linarith
  rw [L2In_self_eq_spatial_sq, L2In_self_eq_spatial_sq] at hsq
  have hsu : 0 ≤ spatial p 0 u := by simp only [spatial, ↓reduceIte]; exact Real.sqrt_nonneg _
  have hsv : 0 ≤ spatial p 0 v := by simp only [spatial, ↓reduceIte]; exact Real.sqrt_nonneg _
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt (by rwa [← mul_pow] at hsq)).trans_eq (Real.sqrt_sq (mul_nonneg hsu hsv))

private lemma L2In_split (p : Model) (u v : X) :
    L2In p u v = avg u * avg v + L2In p (Q u) (Q v) := by
  rw [L2In, (summable_coef_mul' p u v).tsum_eq_zero_add,
    L2In, (summable_coef_mul' p (Q u) (Q v)).tsum_eq_zero_add]
  have hQ0 : coef p (Q u) 0 = 0 := by simp [coef, Q_apply]
  have htail : ∑' b : ℕ, coef p u (b + 1) * coef p v (b + 1) =
      ∑' b : ℕ, coef p (Q u) (b + 1) * coef p (Q v) (b + 1) :=
    tsum_congr fun b => by simp [coef, Q_apply]
  rw [hQ0, zero_mul, zero_add, htail]
  simp only [coef, q_zero, Real.sqrt_one, div_one, avg]

lemma abs_L2In_fderiv_F_u_le {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v w : X}
    {M : ℝ} (hs : safe p e u v) (hw : proj n w = w)
    (hd1 : ∀ x ∈ domK p, |fderiv ℝ p.f (value p u x, value p v x, e) (1, 0, 0)| ≤ M) :
    |L2In p (fderiv ℝ (fun u' => F p n e u' v) u w) w| ≤ M * L2In p w w := by
  let r1 : Reaction := fun z => fderiv ℝ p.f z (1, 0, 0)
  have hr : ∀ x ∈ domK p, ContDiffAt ℝ 1 r1 (value p u x, value p v x, e) := fun x hx =>
    ((contDiffAt_f_reaction (hs.1 x hx).1).fderiv_right
      (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const
  let b1 : X := bundle (pointwise p r1 e u v)
  have hmem : Memℓp (pointwise p r1 e u v) 2 := (pointwise_eq_reconCLM hL hr).1
  have hcont : ContinuousOn (fun x => r1 (value p u x, value p v x, e)) (domK p) :=
    fun x hx => (ContinuousAt.comp (g := r1) (f := fun s : ℝ => (value p u s, value p v s, e))
      (hr x hx).continuousAt
      ((continuous_value hL u).continuousAt.prodMk
        ((continuous_value hL v).continuousAt.prodMk continuousAt_const))).continuousWithinAt
  have hval : ∀ x ∈ domK p, value p b1 x = r1 (value p u x, value p v x, e) :=
    value_analysis_eq hL hcont hmem
  have hsq_eq : L2In p w w = (∫ x in -(p.L / 2)..(p.L / 2), (value p w x) ^ 2) / p.L := by
    unfold L2In
    rw [tsum_coef_mul_eq_integral hL w w]
    congr 1; refine intervalIntegral.integral_congr fun _ _ => (sq _).symm
  have hproj_eq : L2In p (proj n (mulX p b1 w)) w = L2In p (mulX p b1 w) w :=
    tsum_congr fun j => by
      by_cases h : n = 0 ∨ j < n
      · simp [coef, proj_apply, h]
      · have hw0 : w j = 0 := by rw [← hw, proj_apply, ite_eq_right h]
        simp [coef, hw0]
  have hint_eq : L2In p (fderiv ℝ (fun u' => F p n e u' v) u w) w =
      (∫ x in -(p.L / 2)..(p.L / 2), r1 (value p u x, value p v x, e) * (value p w x) ^ 2) / p.L := by
    rw [fderiv_F_u_eq_mulX hL n hs, hproj_eq]
    unfold L2In
    rw [tsum_coef_mul_eq_integral hL (mulX p b1 w) w]
    congr 1; refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    rw [value_mulX hL b1 w hx, hval x hx]; ring
  have hint_abs : IntervalIntegrable
      (fun x => |r1 (value p u x, value p v x, e) * (value p w x) ^ 2|) volume (-(p.L / 2)) (p.L / 2) :=
    (hcont.mul ((continuous_value hL w).pow 2).continuousOn).norm.intervalIntegrable_of_Icc (by linarith)
  have hint_M : IntervalIntegrable
      (fun x => M * (value p w x) ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
    (continuous_const.mul ((continuous_value hL w).pow 2)).intervalIntegrable _ _
  have hmono : (∫ x in -(p.L / 2)..(p.L / 2), |r1 (value p u x, value p v x, e) * (value p w x) ^ 2|) ≤
      ∫ x in -(p.L / 2)..(p.L / 2), M * (value p w x) ^ 2 :=
    intervalIntegral.integral_mono_on (by linarith) hint_abs hint_M fun x hx => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (value p w x))]
      exact mul_le_mul_of_nonneg_right (hd1 x hx) (sq_nonneg _)
  rw [hint_eq, hsq_eq, abs_div, abs_of_pos hL]
  calc |∫ x in -(p.L / 2)..(p.L / 2), r1 (value p u x, value p v x, e) * (value p w x) ^ 2| / p.L
      ≤ (∫ x in -(p.L / 2)..(p.L / 2), |r1 (value p u x, value p v x, e) * (value p w x) ^ 2|) / p.L :=
        div_le_div_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs (by linarith)) hL.le
    _ ≤ (∫ x in -(p.L / 2)..(p.L / 2), M * (value p w x) ^ 2) / p.L :=
        div_le_div_of_nonneg_right hmono hL.le
    _ = M * ((∫ x in -(p.L / 2)..(p.L / 2), (value p w x) ^ 2) / p.L) := by
        rw [intervalIntegral.integral_const_mul]; ring

private lemma spatial_zero_Q_deriv_graphU_a_le {p : Model} (hL : 0 < p.L) (gp : GraphParams p)
    (n : ℕ) (a : ℝ) {v : X} (hv_R : ‖v‖ < gp.R_g) :
    spatial p 0 (Q (deriv (fun b => graphU p hL gp n b v) a)) ≤ 1 / 4 := by
  have hfl_d : DifferentiableAt ℝ (fun b => graphFluct p hL gp n b v) a :=
    ((contDiffAt_graphFluct_five hL gp n a hv_R).comp a
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have h1 : HasDerivAt flat (flat 1) a :=
    Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_id a)
  have hhd : HasDerivAt (fun b => graphU p hL gp n b v)
      (flat 1 + deriv (fun b => graphFluct p hL gp n b v) a) a := h1.add hfl_d.hasDerivAt
  have hfl0 : avg (deriv (fun b => graphFluct p hL gp n b v) a) = 0 := by
    have h := (avgCLM.hasFDerivAt.comp_hasDerivAt a hfl_d.hasDerivAt).deriv
    have hc : (avgCLM ∘ fun b => graphFluct p hL gp n b v) = fun _ => 0 :=
      funext fun b => avg_graphFluct hL gp n b hv_R
    rw [hc, deriv_const] at h; exact h.symm
  have hQUa_eq : Q (deriv (fun b => graphU p hL gp n b v) a) =
      deriv (fun b => graphFluct p hL gp n b v) a := by
    rw [hhd.deriv]
    ext j; simp only [Q_apply, lp.coeFn_add, Pi.add_apply, flat_apply]
    by_cases hj : j = 0
    · subst hj; simpa [avg] using hfl0.symm
    · simp [hj]
  have hsp_le : spatial p 0 (Q (deriv (fun b => graphU p hL gp n b v) a)) ≤
      ‖Q (deriv (fun b => graphU p hL gp n b v) a)‖ := by
    simp only [spatial, ↓reduceIte]
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_tsum]
    refine Real.sqrt_le_sqrt ((summable_coef_sq' p _).tsum_le_tsum (fun j => ?_) (summable_sq _))
    unfold coef; rw [div_pow, Real.sq_sqrt (q_pos p j).le]
    exact div_le_self (sq_nonneg _) (q_ge_one p j)
  rw [hQUa_eq] at hsp_le ⊢
  exact hsp_le.trans (norm_deriv_graphFluct_a_le hL gp n a hv_R)

/-- `L²` coercivity of `L(v) = Δ + D_u F(U(v), v)` along the attracting branch:
`⟨L(v) e, e⟩_{L²} ≤ -c_e * ‖e‖₀²` with `c_e = min (-A_a) (μ₁ / 2) / 4` (uniform in `n`). -/
lemma L2_coercive_lower {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v e d_e : X} (hon : onLower p n (buildChart fc n) v)
    (hh : 0 < (buildChart fc n).height v) (he_p : proj n e = e) (hd_e : lap p e d_e)
    (hd1_small : ∀ x ∈ domK p,
      |fderiv ℝ p.f (value p ((buildChart fc n).lower v) x, value p v x, 0) (1, 0, 0)| ≤ μ p 1 / 8) :
    let g := buildChart fc n
    let Aa := deriv (fun b => speed p n g b v) (g.low v)
    let Fu := fderiv ℝ (fun u' => F p n 0 u' v) (g.lower v)
    L2In p (d_e + Fu e) e ≤ -(min (-Aa) (μ p 1 / 2) / 4) * (spatial p 0 e) ^ 2 := by
  intro g Aa Fu
  let hL := fc.fb.hL
  let gp := fc.fb.gp
  let a := g.low v
  let Ua := deriv (fun b => g.U b v) a
  have ha_Ac : |a| < fc.A_c := hon.2.1
  have hvV : ‖v‖ < fc.V_c := hon.1.2.1
  have ha0 : |a| < fc.fb.A₀ := by linarith [ha_Ac, fc.hA_eq, fc.fb.hA₀_pos]
  have hv0 : ‖v‖ < fc.fb.V₀ := by linarith [hvV, fc.hV_eq, fc.fb.hV₀_pos]
  have ha_gp : |a| < gp.A_g := lt_of_lt_of_le ha0 fc.fb.hA₀_le
  have hv_gp : ‖v‖ < gp.V_g := lt_of_lt_of_le hv0 fc.fb.hV₀_le
  have hv_R : ‖v‖ < gp.R_g := lt_of_lt_of_le hv_gp gp.hV_le_R
  have hAa_neg : Aa < 0 := (hon.2.2.2.2.2.2 hh).2.2
  have hUa_avg : avg Ua = 1 := avg_deriv_graphU_a hL gp n a hv_R
  have hUa_p : proj n Ua = Ua := proj_deriv_graphU_a hL gp n a hv_R
  have hQUa_le : spatial p 0 (Q Ua) ≤ 1 / 4 :=
    spatial_zero_Q_deriv_graphU_a_le hL gp n a hv_R
  have hUa_norm_sq : 1 ≤ L2In p Ua Ua := by
    rw [L2In_split, hUa_avg, mul_one, L2In_self_eq_spatial_sq]
    linarith [sq_nonneg (spatial p 0 (Q Ua))]
  -- `L²`-orthogonal split `e = c • Ua + w` with `L2In p w Ua = 0`:
  set c := L2In p e Ua / L2In p Ua Ua
  set w := e - c • Ua
  have hLUa_eq : lap p Ua (Aa • Ua - Fu Ua) := lap_deriv_graphU_a hL gp n g rfl ha_gp hv_gp hon.2.2.1
  have hdw_lap : lap p w (d_e - c • (Aa • Ua - Fu Ua)) := fun j => by
    have h1 := hd_e j; have h2 := hLUa_eq j
    change (d_e - c • (Aa • Ua - Fu Ua)) j = -μ p j * (e - c • Ua) j
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linarith [h1, congrArg (c * ·) h2]
  have hw_orth : L2In p w Ua = 0 := by
    change L2In p (e - c • Ua) Ua = 0
    rw [sub_eq_add_neg, L2In_add_left, show -(c • Ua) = (-c) • Ua by simp, L2In_smul_left]
    dsimp only [c]; field_simp [show L2In p Ua Ua ≠ 0 by linarith]; ring
  have hs_u : safe p 0 (g.lower v) v := safe_graphU hL gp n ha_gp hv_gp
  have hwp : proj n w = w := by
    rw [← projCLM_eq_proj, map_sub, map_smul, projCLM_eq_proj, projCLM_eq_proj, he_p, hUa_p]
  have hcross : L2In p (d_e - c • (Aa • Ua - Fu Ua) + Fu w) Ua = 0 := by
    have hlap_symm : L2In p (d_e - c • (Aa • Ua - Fu Ua)) Ua = L2In p w (Aa • Ua - Fu Ua) :=
      tsum_congr fun j => by unfold coef; rw [hdw_lap j, hLUa_eq j]; ring
    have hFu_symm : L2In p (Fu w) Ua = L2In p w (Fu Ua) :=
      fderiv_F_u_selfAdjoint hL n hs_u hwp hUa_p
    rw [L2In_add_left, hlap_symm, hFu_symm, L2In_comm p w (Aa • Ua - Fu Ua), L2In_comm p w (Fu Ua),
      ← L2In_add_left, show Aa • Ua - Fu Ua + Fu Ua = Aa • Ua by abel, L2In_smul_left, L2In_comm, hw_orth, mul_zero]
  have hquad_split : L2In p (d_e + Fu e) e =
      c ^ 2 * Aa * L2In p Ua Ua + L2In p (d_e - c • (Aa • Ua - Fu Ua) + Fu w) w := by
    have hLe_eq : d_e + Fu e = (c * Aa) • Ua + (d_e - c • (Aa • Ua - Fu Ua) + Fu w) := by
      have he_eq : e = c • Ua + w := by dsimp only [w]; abel
      have hFu_eq : Fu e = c • Fu Ua + Fu w := by rw [he_eq, map_add, map_smul]
      rw [hFu_eq]; module
    have he_eq : e = c • Ua + w := by dsimp only [w]; abel
    have hA1 : L2In p Ua w = 0 := by rw [L2In_comm, hw_orth]
    rw [hLe_eq, he_eq, L2In_add_left, L2In_add_right, L2In_add_right,
      L2In_smul_left, L2In_smul_right, L2In_smul_left, L2In_smul_right,
      hA1, hcross]
    ring
  have hFu_L2_le : |L2In p (Fu w) w| ≤ (μ p 1 / 8) * L2In p w w :=
    abs_L2In_fderiv_F_u_le hL n hs_u hwp hd1_small
  have havg_w : |avg w| ≤ (1 / 4 : ℝ) * spatial p 0 (Q w) := by
    have h0 := hw_orth
    rw [L2In_split, hUa_avg, mul_one] at h0
    have hcs := L2In_cauchy_schwarz p (Q w) (Q Ua)
    have heq : avg w = -L2In p (Q w) (Q Ua) := by linarith
    rw [heq, abs_neg]
    exact hcs.trans ((mul_le_mul_of_nonneg_left hQUa_le
      (by simp only [spatial, ↓reduceIte]; exact Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
  have hL2_w_le : L2In p (d_e - c • (Aa • Ua - Fu Ua) + Fu w) w ≤ -(μ p 1 / 2) * L2In p w w := by
    have hdir : L2In p (d_e - c • (Aa • Ua - Fu Ua)) w ≤ -(μ p 1 * L2In p (Q w) (Q w)) := by
      rw [L2In, show -(μ p 1 * L2In p (Q w) (Q w)) = ∑' j : ℕ, -(μ p 1 * (coef p (Q w) j) ^ 2) by
        rw [tsum_neg, tsum_mul_left]; unfold L2In; congr 2; exact tsum_congr fun j => (sq _).symm]
      refine (summable_coef_mul' p _ w).tsum_le_tsum (fun j => ?_)
        (((summable_coef_sq' p (Q w)).mul_left (μ p 1)).neg)
      by_cases hj : j = 0
      · subst hj; unfold coef; rw [hdw_lap 0, mu_zero, Q_apply]; simp
      · have hQ : coef p (Q w) j = coef p w j := by simp [coef, Q_apply, hj]
        have hμ := mu_one_le (p := p) (Nat.one_le_iff_ne_zero.mpr hj)
        have hpt : coef p (d_e - c • (Aa • Ua - Fu Ua)) j * coef p w j = -(μ p j * (coef p w j) ^ 2) := by
          unfold coef; rw [hdw_lap j]; ring
        rw [hpt, hQ]; nlinarith [sq_nonneg (coef p w j)]
    have hnorm_w : L2In p w w ≤ (17 / 16 : ℝ) * L2In p (Q w) (Q w) := by
      rw [L2In_split, L2In_self_eq_spatial_sq]
      have h1 : (avg w) ^ 2 ≤ (1 / 16 : ℝ) * (spatial p 0 (Q w)) ^ 2 := by
        rw [← sq_abs (avg w)]; nlinarith [havg_w, abs_nonneg (avg w)]
      linarith
    have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
    have hFu_hi : L2In p (Fu w) w ≤ (μ p 1 / 8) * L2In p w w := (abs_le.mp hFu_L2_le).2
    have hQ_ge : (16 / 17 : ℝ) * L2In p w w ≤ L2In p (Q w) (Q w) := by linarith [hnorm_w]
    have hμ_ge : μ p 1 * ((16 / 17 : ℝ) * L2In p w w) ≤ μ p 1 * L2In p (Q w) (Q w) :=
      mul_le_mul_of_nonneg_left hQ_ge hμ1.le
    have hw_nn : 0 ≤ L2In p w w := by rw [L2In_self_eq_spatial_sq]; exact sq_nonneg _
    rw [L2In_add_left]
    nlinarith [hdir, hFu_hi, hμ_ge, hμ1, hw_nn]
  have hnorm_e_sq : (spatial p 0 e) ^ 2 = c ^ 2 * L2In p Ua Ua + L2In p w w := by
    rw [← L2In_self_eq_spatial_sq]
    have he_eq : e = c • Ua + w := by dsimp only [w]; abel
    have hA1 : L2In p Ua w = 0 := by rw [L2In_comm, hw_orth]
    rw [he_eq, L2In_add_left, L2In_add_right, L2In_add_right,
      L2In_smul_left, L2In_smul_right, L2In_smul_left, L2In_smul_right,
      hw_orth, hA1]
    ring
  rw [hquad_split, hnorm_e_sq]
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hm_lo : min (-Aa) (μ p 1 / 2) ≤ -Aa := min_le_left _ _
  have hm_hi : min (-Aa) (μ p 1 / 2) ≤ μ p 1 / 2 := min_le_right _ _
  have hwn : 0 ≤ L2In p w w := by rw [L2In_self_eq_spatial_sq]; exact sq_nonneg _
  have hcu : 0 ≤ c ^ 2 * L2In p Ua Ua := mul_nonneg (sq_nonneg c) (by linarith)
  have h1 : c ^ 2 * Aa * L2In p Ua Ua ≤ -min (-Aa) (μ p 1 / 2) * (c ^ 2 * L2In p Ua Ua) := by
    have : Aa ≤ -min (-Aa) (μ p 1 / 2) := by linarith
    calc c ^ 2 * Aa * L2In p Ua Ua = Aa * (c ^ 2 * L2In p Ua Ua) := by ring
      _ ≤ -min (-Aa) (μ p 1 / 2) * (c ^ 2 * L2In p Ua Ua) := mul_le_mul_of_nonneg_right this hcu
  have h2 : -(μ p 1 / 2) * L2In p w w ≤ -min (-Aa) (μ p 1 / 2) * L2In p w w :=
    mul_le_mul_of_nonneg_right (by linarith) hwn
  have hm_pos : 0 < min (-Aa) (μ p 1 / 2) := lt_min (by linarith) (by positivity)
  have h3 : -min (-Aa) (μ p 1 / 2) * (c ^ 2 * L2In p Ua Ua + L2In p w w) ≤
      -(min (-Aa) (μ p 1 / 2) / 4) * (c ^ 2 * L2In p Ua Ua + L2In p w w) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith [h1, h2, h3, hL2_w_le]

/-! ### 4. Heat semigroup `L² ↔ X` helpers -/

lemma norm_heat_le_spatial_zero {p : Model} {s : ℝ} (hs : 0 < s) (y : X) :
    ‖heat p s y‖ ≤ (1 + (2 * s)⁻¹ ^ (1 / 2 : ℝ)) * spatial p 0 y := by
  have hpt : ∀ j : ℕ, (heat p s y j) ^ 2 ≤ (1 + (2 * s)⁻¹) * (coef p y j) ^ 2 := fun j => by
    rw [heat_apply p s hs.le]; unfold coef
    rw [div_pow, Real.sq_sqrt (q_pos p j).le, mul_pow]
    have hbound : q p j * Real.exp (-2 * μ p j * s) ≤ 1 + (2 * s)⁻¹ := by
      have hexp1 : Real.exp (-2 * μ p j * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mu_nonneg p j])
      have hexp2 : (2 * μ p j * s) * Real.exp (-2 * μ p j * s) ≤ 1 := by
        have h := Real.add_one_le_exp (2 * μ p j * s)
        have hpos : 0 < Real.exp (2 * μ p j * s) := Real.exp_pos _
        calc (2 * μ p j * s) * Real.exp (-2 * μ p j * s)
            = (2 * μ p j * s) / Real.exp (2 * μ p j * s) := by rw [show -2 * μ p j * s = -(2 * μ p j * s) by ring, Real.exp_neg, div_eq_mul_inv]
          _ ≤ 1 := (div_le_one hpos).mpr (by linarith)
      unfold q
      have hμe : μ p j * Real.exp (-2 * μ p j * s) ≤ (2 * s)⁻¹ := by
        have := mul_le_mul_of_nonneg_left hexp2 (inv_nonneg.mpr (by linarith : 0 ≤ 2 * s))
        rw [show (2 * s)⁻¹ * (2 * μ p j * s * Real.exp (-2 * μ p j * s)) = μ p j * Real.exp (-2 * μ p j * s) by
          field_simp [hs.ne'], mul_one] at this
        exact this
      linarith
    have hq_pos := q_pos p j
    have heq : Real.exp (-μ p j * s) ^ 2 = Real.exp (-2 * μ p j * s) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [heq, mul_div_assoc']
    exact (le_div_iff₀ hq_pos).mpr (by nlinarith [sq_nonneg (y j)])
  have hsq : ‖heat p s y‖ ^ 2 ≤ (1 + (2 * s)⁻¹) * (spatial p 0 y) ^ 2 := by
    rw [norm_sq_eq_tsum]; simp only [spatial, ↓reduceIte]
    rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _), ← tsum_mul_left]
    exact (summable_sq _).tsum_le_tsum hpt ((summable_coef_sq' p y).mul_left _)
  have hfac : 1 + (2 * s)⁻¹ ≤ (1 + (2 * s)⁻¹ ^ (1 / 2 : ℝ)) ^ 2 := by
    have h1 : 0 ≤ (2 * s)⁻¹ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    have h2 : ((2 * s)⁻¹ ^ (1 / 2 : ℝ)) ^ 2 = (2 * s)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (2 * s)⁻¹)]; norm_num
    nlinarith
  have hsn : 0 ≤ spatial p 0 y := by simp only [spatial, ↓reduceIte]; exact Real.sqrt_nonneg _
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact (Real.sqrt_le_sqrt (hsq.trans (mul_le_mul_of_nonneg_right hfac (sq_nonneg _)))).trans_eq
    (by rw [← mul_pow, Real.sqrt_sq (by positivity)])

lemma spatial_zero_heat_sub_le {p : Model} {s : ℝ} (hs : 0 ≤ s) (y : X) :
    spatial p 0 (heat p s y - y) ≤ Real.sqrt s * ‖y‖ := by
  simp only [spatial, ↓reduceIte]
  rw [← Real.sqrt_sq (Real.sqrt_nonneg s), ← Real.sqrt_sq (norm_nonneg y),
    ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Real.sq_sqrt hs, norm_sq_eq_tsum, ← tsum_mul_left]
  refine (summable_coef_sq' p _).tsum_le_tsum (fun j => ?_) ((summable_sq y).mul_left s)
  unfold coef; rw [lp.coeFn_sub, Pi.sub_apply, heat_apply p s hs, div_pow, Real.sq_sqrt (q_pos p j).le]
  have h1 : (Real.exp (-μ p j * s) - 1) ^ 2 ≤ μ p j * s := by
    set x := μ p j * s
    rw [show -μ p j * s = -x by dsimp only [x]; ring]
    have hx : 0 ≤ x := mul_nonneg (mu_nonneg p j) hs
    have hlo : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hhi : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rcases le_or_gt x 1 with hx1 | hx1
    · have hsq1 : (Real.exp (-x) - 1) ^ 2 ≤ x ^ 2 := by nlinarith
      exact hsq1.trans (by nlinarith [hx, hx1])
    · have hsq2 : (Real.exp (-x) - 1) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-x)]
      exact hsq2.trans hx1.le
  have hμq : μ p j / q p j ≤ 1 := (div_le_one (q_pos p j)).mpr (by unfold q; linarith)
  have hfrac : (Real.exp (-μ p j * s) - 1) ^ 2 / q p j ≤ s := by
    calc (Real.exp (-μ p j * s) - 1) ^ 2 / q p j
        ≤ (μ p j * s) / q p j := div_le_div_of_nonneg_right h1 (q_pos p j).le
      _ = (μ p j / q p j) * s := by ring
      _ ≤ 1 * s := mul_le_mul_of_nonneg_right hμq hs
      _ = s := one_mul s
  rw [show (Real.exp (-μ p j * s) * y j - y j) ^ 2 / q p j =
      (Real.exp (-μ p j * s) - 1) ^ 2 / q p j * (y j) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)

lemma norm_heat_sub_self_of_X2 {p : Model} {y : X}
    (hy : Summable fun j : ℕ => q p j * (y j) ^ 2) {s : ℝ} (hs : 0 ≤ s) :
    ‖heat p s y - y‖ ≤ Real.sqrt s * Real.sqrt (∑' j : ℕ, q p j * (y j) ^ 2) := by
  have hnn_sum : 0 ≤ ∑' j : ℕ, q p j * (y j) ^ 2 :=
    tsum_nonneg fun j => mul_nonneg (q_pos p j).le (sq_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_tsum,
    ← Real.sqrt_sq (Real.sqrt_nonneg s), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Real.sq_sqrt hs, ← tsum_mul_left]
  refine (summable_sq _).tsum_le_tsum (fun j => ?_) (hy.mul_left s)
  rw [lp.coeFn_sub, Pi.sub_apply, heat_apply p s hs]
  have h1 : (Real.exp (-μ p j * s) - 1) ^ 2 ≤ μ p j * s := by
    set x := μ p j * s
    rw [show -μ p j * s = -x by dsimp only [x]; ring]
    have hx : 0 ≤ x := mul_nonneg (mu_nonneg p j) hs
    have hlo : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hhi : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rcases le_or_gt x 1 with hx1 | hx1
    · nlinarith [hx, hx1]
    · nlinarith [Real.exp_pos (-x)]
  have hμq : μ p j ≤ q p j := by unfold q; linarith
  calc (Real.exp (-μ p j * s) * y j - y j) ^ 2
      = (Real.exp (-μ p j * s) - 1) ^ 2 * (y j) ^ 2 := by ring
    _ ≤ (μ p j * s) * (y j) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = s * (μ p j * (y j) ^ 2) := by ring
    _ ≤ s * (q p j * (y j) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμq (sq_nonneg _)) hs

end FoldExit.Incoming
