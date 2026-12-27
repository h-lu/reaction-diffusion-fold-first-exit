module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.Bridge
public import Solution.PDE.Mild
public import Solution.Geometry.Graph
public import Solution.Geometry.GraphInvariance
public import Solution.Geometry.FoldChart
public import Solution.Geometry.Reduced
public import Solution.Incoming.Elliptic
public import Solution.Incoming.LinearLip
public import Solution.Incoming.CoupledPDE
public import Solution.Incoming.CoupledFlow
public import Solution.Incoming.TrackingUtil
public import Solution.Incoming.VelSmooth
public import Solution.Incoming.StripHelpers
import all Mathlib.Basic.Real.Basic

public section

/-! # Section 4.1: Strip Tracking (4.2) and Transverse Bound (4.6)–(4.8)

Rank-uniform (`n : ℕ`, including PDE `n = 0`):
- `strip_bounds` (eq. 4.2): on `[0, T]` with `e * T ≤ b / 2`,
  `‖u t - g.lower (v t)‖ ≤ exp(-√b t) ‖u₀ - g.lower v₀‖ + C_w e` and `‖v t - r_orb.path (e * t)‖ ≤ C_v e`.
- `y_transverse_bound` (eq. 4.6–4.8): on `[t₀, T]` (`t₀ ≥ 2`, `e * t₀ ≥ b / 4`),
  `‖u t - g.U (avg (u t)) (v t)‖ ≤ K_y e` (using `VelSmooth.norm_V_slow_of_coupled` + `graphFluct_lipschitz_v`).
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff NNReal

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

/-! ### 1. Equation (4.2): Strip tracking on `[0, b / (2 * e)]` -/

private lemma strip_w_gronwall {p : Model} {n : ℕ} {b T e C_Fe M_bU : ℝ}
    {u₀ U0 : X} {w src_w : ℝ → X}
    (hb : 0 < b) (hT : 0 < T) (he : 0 < e) (hC_Fe : 0 ≤ C_Fe) (hM_bU : 0 ≤ M_bU)
    (hw_mild : mild p n 1 0 (Icc 0 T) (u₀ - U0) src_w w)
    (hsrc_c : ContinuousOn src_w (Icc 0 T))
    (hsrc_bd : ∀ r ∈ Icc 0 T,
      ‖src_w r - (-(17 / 10 : ℝ) * Real.sqrt b) • w r‖ ≤
        (7 / 10 : ℝ) * Real.sqrt b * ‖w r‖ + (C_Fe + M_bU) * e) :
    ∀ t ∈ Icc 0 T,
      ‖w t‖ ≤ Real.exp (-Real.sqrt b * t) * ‖u₀ - U0‖ + ((C_Fe + M_bU) / Real.sqrt b) * e := by
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  let m : ℝ := -(17 / 10 : ℝ) * Real.sqrt b
  have hw_c : ContinuousOn w (Icc 0 T) := hw_mild.2.1
  have hsh := mild_shift hT.le hw_mild hsrc_c (m := m)
  have hgr := gronwall_forcing_exp (u := fun t => Real.exp (-m * t) * ‖w t‖)
    (g := fun s => Real.exp (-m * s) * ((C_Fe + M_bU) * e))
    (a := 0) (b := T) (A := ‖u₀ - U0‖) (K := (7 / 10 : ℝ) * Real.sqrt b)
    hT.le (by positivity)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hw_c.norm)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul continuousOn_const)
    fun t ht => by
      have heq := hsh t ht; rw [sub_zero] at heq
      have hc_diff : ContinuousOn (fun r => src_w r - m • w r) (Icc 0 t) :=
        (hsrc_c.sub ((continuous_const_smul m).comp_continuousOn hw_c)).mono (Icc_subset_Icc_right ht.2)
      have htri : ‖w t‖ ≤ Real.exp (m * t) * ‖u₀ - U0‖ +
          ∫ r in (0 : ℝ)..t, Real.exp (m * (t - r)) * ‖src_w r - m • w r‖ := by
        rw [heq]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (norm_heat_le p ht.1 _) (Real.exp_pos _).le
        · refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
            (intervalIntegral.integral_mono_on ht.1
              ((continuous_smul.comp_continuousOn
                ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.prodMk
                  (continuousOn_heat_apply_pair p (s := fun r => t - r) (u := fun r => src_w r - m • w r)
                    (continuousOn_const.sub continuousOn_id) (fun _ (hs : _ ∈ Icc 0 t) => sub_nonneg.mpr hs.2) hc_diff))).norm.intervalIntegrable_of_Icc ht.1)
              (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
                hc_diff.norm).intervalIntegrable_of_Icc ht.1)
              fun r hr => by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_left (norm_heat_le p (sub_nonneg.mpr hr.2) _) (Real.exp_pos _).le)
      have hmul := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-m * t)).le
      rw [mul_add, ← mul_assoc, ← Real.exp_add, show -m * t + m * t = 0 by ring, Real.exp_zero, one_mul,
        ← intervalIntegral.integral_const_mul] at hmul
      have hi_a : IntervalIntegrable (fun r : ℝ => Real.exp (-m * r) * ((C_Fe + M_bU) * e)) volume 0 t :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).intervalIntegrable 0 t
      have hi_b : IntervalIntegrable (fun r : ℝ => (7 / 10 : ℝ) * Real.sqrt b * (Real.exp (-m * r) * ‖w r‖)) volume 0 t :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hw_c.mono (Icc_subset_Icc_right ht.2)).norm).const_mul ((7 / 10 : ℝ) * Real.sqrt b)).intervalIntegrable_of_Icc ht.1
      have hi_l : IntervalIntegrable (fun r : ℝ => Real.exp (-m * t) * (Real.exp (m * (t - r)) * ‖src_w r - m • w r‖)) volume 0 t :=
        ((continuousOn_const (c := Real.exp (-m * t))).mul
          ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
            hc_diff.norm)).intervalIntegrable_of_Icc ht.1
      have hint : ∫ r in (0 : ℝ)..t, Real.exp (-m * t) * (Real.exp (m * (t - r)) * ‖src_w r - m • w r‖) ≤
          (∫ r in (0 : ℝ)..t, Real.exp (-m * r) * ((C_Fe + M_bU) * e)) +
            (7 / 10 : ℝ) * Real.sqrt b * ∫ r in (0 : ℝ)..t, Real.exp (-m * r) * ‖w r‖ := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi_a hi_b]
        refine intervalIntegral.integral_mono_on ht.1 hi_l (hi_a.add hi_b) fun r hr => ?_
        have hexp : Real.exp (-m * t) * Real.exp (m * (t - r)) = Real.exp (-m * r) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← mul_assoc, hexp]
        exact (mul_le_mul_of_nonneg_left (hsrc_bd r ⟨hr.1, hr.2.trans ht.2⟩) (Real.exp_pos _).le).trans_eq (by ring)
      linarith only [hmul, hint]
  intro t ht
  have h1 := mul_le_mul_of_nonneg_left (hgr t ht) (Real.exp_pos (m * t)).le
  rw [← mul_assoc, ← Real.exp_add, show m * t + -m * t = 0 by ring, Real.exp_zero, one_mul,
    mul_add, ← mul_assoc, ← Real.exp_add, ← intervalIntegral.integral_const_mul,
    show m * t + (7 / 10 : ℝ) * Real.sqrt b * (t - 0) = -Real.sqrt b * t by dsimp only [m]; ring] at h1
  refine h1.trans (add_le_add le_rfl ?_)
  have heq_f : ∀ s, Real.exp (m * t) * (Real.exp ((7 / 10 : ℝ) * Real.sqrt b * (t - s)) *
      (Real.exp (-m * s) * ((C_Fe + M_bU) * e))) =
      ((C_Fe + M_bU) * e) * Real.exp (-Real.sqrt b * (t - s)) := fun s => by
    calc _ = ((C_Fe + M_bU) * e) * (Real.exp (m * t) *
          Real.exp ((7 / 10 : ℝ) * Real.sqrt b * (t - s)) * Real.exp (-m * s)) := by ring
      _ = ((C_Fe + M_bU) * e) * Real.exp (m * t + (7 / 10 : ℝ) * Real.sqrt b * (t - s) + -m * s) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ = _ := by congr 2; dsimp only [m]; ring
  simp_rw [heq_f, intervalIntegral.integral_const_mul]
  have hch := intervalIntegral.integral_comp_sub_left (fun r => Real.exp (-Real.sqrt b * r)) t (a := 0) (b := t)
  rw [sub_self, sub_zero] at hch; rw [hch]
  exact (mul_le_mul_of_nonneg_left (int_exp_neg_le hsb_pos) (by positivity)).trans_eq (by ring)

private lemma strip_v_gronwall {p : Model} {n : ℕ} {b T e C_Ge L_Ge C_w L_sl : ℝ}
    {v₀ : X} {v r_path G_src S_src w : ℝ → X}
    (hb : 0 < b) (hT : 0 < T) (he : 0 < e) (hTe : e * T ≤ b / 2)
    (hC_Ge : 0 ≤ C_Ge) (hL_Ge : 0 ≤ L_Ge) (hC_w : 0 ≤ C_w) (hL_sl : 0 < L_sl)
    (hmv : mild p n e 0 (Icc 0 T) v₀ (fun t => e • G_src t) v)
    (hrc : ContinuousOn r_path (Icc 0 T))
    (hrm : ∀ s ∈ Icc 0 T, r_path s = heat p (e * s) v₀ +
      ∫ τ in (0 : ℝ)..s, heat p (e * (s - τ)) (e • S_src τ))
    (hGc : ContinuousOn G_src (Icc 0 T)) (hSc : ContinuousOn S_src (Icc 0 T))
    (hwc : ContinuousOn w (Icc 0 T))
    (hw_bd : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ Real.exp (-Real.sqrt b * t) * ‖w 0‖ + C_w * e)
    (hdiff : ∀ t ∈ Icc 0 T, ‖G_src t - S_src t‖ ≤ C_Ge * e + L_Ge * ‖w t‖ + L_sl * ‖v t - r_path t‖) :
    ∀ t ∈ Icc 0 T, ‖v t - r_path t‖ ≤ Real.exp (L_sl * (b / 2)) *
      ((b / 2) * (C_Ge + L_Ge * C_w) + (L_Ge / Real.sqrt b) * ‖w 0‖) * e := by
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  let d_v : ℝ → X := fun t => v t - r_path t
  have hdv_c : ContinuousOn d_v (Icc 0 T) := hmv.2.1.sub hrc
  have hd_mild : ∀ s ∈ Icc 0 T,
      d_v s = ∫ τ in (0 : ℝ)..s, heat p (e * (s - τ)) (e • (G_src τ - S_src τ)) := fun s hs => by
    obtain ⟨_, hi1, heq1⟩ := hmv.2.2 s hs
    have hi2 : IntervalIntegrable (fun τ => heat p (e * (s - τ)) (e • S_src τ)) volume 0 s :=
      (continuousOn_heat_apply_pair p (s := fun τ => e * (s - τ)) (u := fun τ => e • S_src τ)
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun _ (hτ : _ ∈ Icc 0 s) => mul_nonneg he.le (sub_nonneg.mpr hτ.2))
        ((continuous_const_smul e).comp_continuousOn (hSc.mono (Icc_subset_Icc_right hs.2)))).intervalIntegrable_of_Icc hs.1
    dsimp only [d_v]; rw [heq1, sub_zero, hrm s hs, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    have ht0 : 0 ≤ e * (s - τ) := mul_nonneg he.le (sub_nonneg.mpr (by rw [uIcc_of_le hs.1] at hτ; exact hτ.2))
    rw [← heatCLM_eq_heat p _ ht0, ← heatCLM_eq_heat p _ ht0, ← heatCLM_eq_heat p _ ht0, ← map_sub, smul_sub]
  have hgr := gronwall_forcing_exp (u := fun s => ‖d_v s‖)
    (g := fun s => e * (C_Ge * e + L_Ge * ‖w s‖))
    (a := 0) (b := T) (A := 0) (K := e * L_sl) hT.le (mul_pos he hL_sl) hdv_c.norm
    (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hwc.norm)))
    fun s hs => by
      rw [hd_mild s hs, zero_add]
      have hi1 : IntervalIntegrable (fun r => e * (C_Ge * e + L_Ge * ‖w r‖)) volume 0 s :=
        ((continuousOn_const (c := e)).mul ((continuousOn_const (c := C_Ge * e)).add
          ((continuousOn_const (c := L_Ge)).mul (hwc.mono (Icc_subset_Icc_right hs.2)).norm))).intervalIntegrable_of_Icc hs.1
      have hi2 : IntervalIntegrable (fun r => e * L_sl * ‖d_v r‖) volume 0 s :=
        ((hdv_c.mono (Icc_subset_Icc_right hs.2)).norm.const_mul (e * L_sl)).intervalIntegrable_of_Icc hs.1
      refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
      have hi_l : IntervalIntegrable (fun τ => ‖heat p (e * (s - τ)) (e • (G_src τ - S_src τ))‖) volume 0 s :=
        ((continuousOn_heat_apply_pair p (s := fun τ => e * (s - τ)) (u := fun τ => e • (G_src τ - S_src τ))
          (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
          (fun _ (hτ : _ ∈ Icc 0 s) => mul_nonneg he.le (sub_nonneg.mpr hτ.2))
          ((continuous_const_smul e).comp_continuousOn ((hGc.sub hSc).mono (Icc_subset_Icc_right hs.2)))).norm).intervalIntegrable_of_Icc hs.1
      refine intervalIntegral.integral_mono_on hs.1 hi_l (hi1.add hi2) fun τ hτ => ?_
      have hht := norm_heat_le p (mul_nonneg he.le (sub_nonneg.mpr hτ.2)) (e • (G_src τ - S_src τ))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos he] at hht
      exact hht.trans ((mul_le_mul_of_nonneg_left (hdiff τ ⟨hτ.1, hτ.2.trans hs.2⟩) he.le).trans_eq (by ring))
  intro t ht
  have ht_gr := hgr t ht; rw [mul_zero, zero_add] at ht_gr
  have h1 : ∫ s in (0 : ℝ)..t, Real.exp (e * L_sl * (t - s)) * (e * (C_Ge * e + L_Ge * ‖w s‖)) ≤
      Real.exp (L_sl * (b / 2)) * (e * ∫ s in (0 : ℝ)..t, ((C_Ge + L_Ge * C_w) * e +
        L_Ge * ‖w 0‖ * Real.exp (-Real.sqrt b * s))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
        (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul (hwc.mono (Icc_subset_Icc_right ht.2)).norm)))).intervalIntegrable_of_Icc ht.1)
      ((continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.add
        (continuousOn_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)))).intervalIntegrable_of_Icc ht.1)
      fun s hs => ?_
    have hexp : Real.exp (e * L_sl * (t - s)) ≤ Real.exp (L_sl * (b / 2)) :=
      Real.exp_le_exp.mpr (by
        have := (mul_le_mul_of_nonneg_left (by linarith [hs.1] : t - s ≤ t) he.le).trans
          ((mul_le_mul_of_nonneg_left ht.2 he.le).trans hTe)
        nlinarith)
    have hinner : C_Ge * e + L_Ge * ‖w s‖ ≤ (C_Ge + L_Ge * C_w) * e + L_Ge * ‖w 0‖ * Real.exp (-Real.sqrt b * s) := by
      linarith [mul_le_mul_of_nonneg_left (hw_bd s ⟨hs.1, hs.2.trans ht.2⟩) hL_Ge]
    exact (mul_le_mul hexp (mul_le_mul_of_nonneg_left hinner he.le) (by positivity) (Real.exp_pos _).le).trans_eq (by ring)
  have hI_eval : e * ∫ s in (0 : ℝ)..t, ((C_Ge + L_Ge * C_w) * e +
        L_Ge * ‖w 0‖ * Real.exp (-Real.sqrt b * s)) ≤
      ((b / 2) * (C_Ge + L_Ge * C_w) + (L_Ge / Real.sqrt b) * ‖w 0‖) * e := by
    have hi_c1 : IntervalIntegrable (fun _ : ℝ => (C_Ge + L_Ge * C_w) * e) volume 0 t := intervalIntegrable_const
    have hi_c2 : IntervalIntegrable (fun s : ℝ => L_Ge * ‖w 0‖ * Real.exp (-Real.sqrt b * s)) volume 0 t :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add hi_c1 hi_c2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
    have h1' : e * (t * ((C_Ge + L_Ge * C_w) * e)) ≤ (b / 2) * (C_Ge + L_Ge * C_w) * e := by
      calc _ = (e * t) * ((C_Ge + L_Ge * C_w) * e) := by ring
        _ ≤ (b / 2) * ((C_Ge + L_Ge * C_w) * e) :=
            mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ht.2 he.le).trans hTe) (by positivity)
        _ = _ := by ring
    have h2' : e * (L_Ge * ‖w 0‖ * ∫ s in (0 : ℝ)..t, Real.exp (-Real.sqrt b * s)) ≤
        (L_Ge / Real.sqrt b) * ‖w 0‖ * e :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (int_exp_neg_le hsb_pos)
        (mul_nonneg hL_Ge (norm_nonneg _))) he.le).trans_eq (by ring)
    linarith
  exact ht_gr.trans (h1.trans ((mul_le_mul_of_nonneg_left hI_eval (Real.exp_pos _).le).trans_eq (by ring)))

private lemma strip_U_mild {p : Model} (ip : IncomingParams p) {b : ℝ} (hb : 0 < b)
    {n : ℕ} {e T : ℝ} {u₀ v₀ : X} {u v : ℝ → X}
    (he : e ∈ Ioo 0 ip.e_safe) (hT : 0 < T)
    (hmu : mild p n 1 0 (Icc 0 T) u₀ (fun t => F p n e (u t) (v t)) u)
    (hmv : mild p n e 0 (Icc 0 T) v₀ (fun t => e • G p n e (u t) (v t)) v)
    (hbd : ∀ t ∈ Icc 0 T, ‖u t‖ < ip.R_inc ∧ ‖v t‖ < ip.R_inc)
    (hon_v : ∀ t ∈ Icc 0 T, onLower p n (buildChart ip.rp.fc n) (v t) ∧
      b / 4 ≤ (buildChart ip.rp.fc n).height (v t))
    (hU_c : ContinuousOn (fun t => (buildChart ip.rp.fc n).lower (v t)) (Icc 0 T))
    (hF0_c : ContinuousOn (fun t => F p n 0 ((buildChart ip.rp.fc n).lower (v t)) (v t)) (Icc 0 T))
    (hbU_c : ContinuousOn (fun t =>
      duNeg1 ip.rp.fc n (v t) (lapToNeg1 p (v t) + invQCLM p (G p n e (u t) (v t)))) (Icc 0 T)) :
    let g := buildChart ip.rp.fc n
    let b_U : ℝ → X := fun t => duNeg1 ip.rp.fc n (v t) (lapToNeg1 p (v t) + invQCLM p (G p n e (u t) (v t)))
    mild p n 1 0 (Icc 0 T) (g.lower (v 0)) (fun t => F p n 0 (g.lower (v t)) (v t) + e • b_U t)
      (fun t => g.lower (v t)) := by
  intro g b_U
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  have hv_R : ∀ t ∈ Icc 0 T, ‖v t‖ < ip.rp.fc.fb.gp.R_g := fun t ht => by
    linarith [(hbd t ht).2, ip.hR_inc_le_V, ip.rp.hV_red_le_Vc, ip.rp.fc.hV_eq,
      ip.rp.fc.fb.hV₀_pos, ip.rp.fc.fb.hV₀_le, ip.rp.fc.fb.gp.hV_le_R]
  have hsrc_c : ContinuousOn (fun t => F p n 0 (g.lower (v t)) (v t) + e • b_U t) (Icc 0 T) :=
    hF0_c.add ((continuous_const_smul e).comp_continuousOn hbU_c)
  refine mild_extend_left_zero hT hU_c hsrc_c fun δ hδ => ?_
  refine mild_of_hasDerivAt_lap hδ.2.le (hU_c.mono (Icc_subset_Icc_left hδ.1.le))
    (hsrc_c.mono (Icc_subset_Icc_left hδ.1.le))
    (fun t ht => proj_graphU hL ip.rp.fc.fb.gp n (g.low (v t)) (hv_R t ⟨hδ.1.le.trans ht.1, ht.2⟩))
    fun t ht j => ?_
  have ht0 : t ∈ Ioo 0 T := ⟨lt_trans hδ.1 ht.1, ht.2⟩
  have htT : t ∈ Icc 0 T := ⟨ht0.1.le, ht0.2.le⟩
  obtain ⟨V_s, hVp, hlap_v, _, _, hv_d⟩ :=
    coupled_v_strong_deriv ip n he.1 he.2.le ⟨ht0.1, ht0.2.le⟩ hmu hmv
      (fun r hr => (hbd r hr).1) (fun r hr => (hbd r hr).2)
  have hlow_d : DifferentiableAt ℝ g.low (v t) :=
    ((hon_v t htT).1.2.2.2.2.2.2 (by linarith [(hon_v t htT).2, hb])).2.1.differentiableAt (by norm_num)
  have hU_pair_d : DifferentiableAt ℝ (fun q : ℝ × X => g.U q.1 q.2) (g.low (v t), v t) :=
    (contDiffAt_graphU_five hL ip.rp.fc.fb.gp n (g.low (v t)) (hv_R t htT)).differentiableAt (by norm_num)
  have hU_hd : DifferentiableAt ℝ g.lower (v t) :=
    DifferentiableAt.comp (g := fun q : ℝ × X => g.U q.1 q.2) (f := fun v' : X => (g.low v', v'))
      (v t) hU_pair_d (hlow_d.prodMk differentiableAt_id)
  have hchain : HasDerivAt (fun s => g.lower (v s)) (e • b_U t) t := by
    have h1 := hU_hd.hasFDerivAt.comp_hasDerivAt (l := g.lower) t (hv_d ht0.2)
    rw [map_smul] at h1
    have hdu : fderiv ℝ g.lower (v t) V_s = b_U t := by
      rw [← duNeg1_invQ_eq_fderiv_lower ip.rp.fc n (hon_v t htT).1 (by linarith [(hon_v t htT).2, hb]) hVp]
      congr 1; have hlap_eq := invQCLM_of_lap hlap_v; rw [map_sub] at hlap_eq
      exact eq_add_of_sub_eq' hlap_eq |>.trans (by abel)
    rwa [hdu] at h1
  have ha_lt_g : |g.low (v t)| < ip.rp.fc.fb.gp.A_g := by
    have h1 : |g.low (v t)| < ip.rp.fc.A_c := (hon_v t htT).1.2.1
    linarith [h1, ip.rp.fc.hA_eq, ip.rp.fc.fb.hA₀_pos, ip.rp.fc.fb.hA₀_le]
  have hv_lt_g : ‖v t‖ < ip.rp.fc.fb.gp.V_g := by
    linarith [(hbd t htT).2, ip.hR_inc_le_V, ip.rp.hV_red_le_Vc, ip.rp.fc.hV_eq, ip.rp.fc.fb.hV₀_pos, ip.rp.fc.fb.hV₀_le]
  have hinv := invariantAt_of_fluct_eq hL ip.rp.fc.fb.gp n g rfl ha_lt_g hv_lt_g
  have hlp := hinv.2.2.2.2.2 j
  rw [show avg (F p n 0 (g.U (g.low (v t)) (v t)) (v t)) = 0 from (hon_v t htT).1.2.2.1,
    zero_smul, zero_sub] at hlp
  refine ((coordCLM j).hasFDerivAt.comp_hasDerivAt (l := coordCLM j) t hchain).congr_deriv ?_
  change e * b_U t j = -μ p j * g.lower (v t) j + (F p n 0 (g.lower (v t)) (v t) j + e * b_U t j)
  change -F p n 0 (g.lower (v t)) (v t) j = -μ p j * g.lower (v t) j at hlp; linarith

private lemma strip_slow_mild_and_diff {p : Model} (ip : IncomingParams p)
    {b : ℝ} (hb : 0 < b) (hb_max : b < ip.rp.b_max)
    {n : ℕ} {e T : ℝ} {v₀ : X} {u v : ℝ → X} {r_orb : Contact}
    (hred : reduced p n (buildChart ip.rp.fc n) r_orb v₀)
    (he : e ∈ Ioo 0 ip.e_safe) (hT : 0 < T) (hTe : e * T ≤ b / 2)
    (hmv : mild p n e 0 (Icc 0 T) v₀ (fun t => e • G p n e (u t) (v t)) v)
    (hbd : ∀ t ∈ Icc 0 T, ‖u t‖ < ip.R_inc ∧ ‖v t‖ < ip.R_inc)
    (hU_lt : ∀ t ∈ Icc 0 T, ‖(buildChart ip.rp.fc n).lower (v t)‖ < ip.R_inc)
    (hon_v : ∀ t ∈ Icc 0 T, onLower p n (buildChart ip.rp.fc n) (v t) ∧
      b / 4 ≤ (buildChart ip.rp.fc n).height (v t) ∧
      ‖v t‖ < ip.rp.V_red ∧ ‖Q (v t)‖ < ip.rp.Z_red ∧
      |(buildChart ip.rp.fc n).low (v t)| < ip.rp.A_red)
    (hred_dom : ∀ θ ∈ Icc 0 (b / 2), onLower p n (buildChart ip.rp.fc n) (r_orb.path θ) ∧
      b / 4 ≤ (buildChart ip.rp.fc n).height (r_orb.path θ) ∧
      ‖r_orb.path θ‖ < ip.rp.V_red ∧ ‖Q (r_orb.path θ)‖ < ip.rp.Z_red ∧
      |(buildChart ip.rp.fc n).low (r_orb.path θ)| < ip.rp.A_red)
    (hr_T : b / 2 ≤ r_orb.T) :
    let g := buildChart ip.rp.fc n
    let L_sl := ip.rp.C_slow_L / Real.sqrt (b / 4)
    (∀ s ∈ Icc 0 T, r_orb.path (e * s) = heat p (e * s) v₀ +
      ∫ τ in (0 : ℝ)..s, heat p (e * (s - τ)) (e • slow p n g (r_orb.path (e * τ)))) ∧
    (∀ τ ∈ Icc 0 T, ‖G p n e (u τ) (v τ) - slow p n g (r_orb.path (e * τ))‖ ≤
      ip.C_Ge * e + ip.L_G_e * ‖u τ - g.lower (v τ)‖ + L_sl * ‖v τ - r_orb.path (e * τ)‖) := by
  intro g L_sl
  have he_m : e ∈ Icc 0 ip.e_safe := ⟨he.1.le, he.2.le⟩
  refine ⟨fun s hs => ?_, fun τ hτ => ?_⟩
  · obtain ⟨_, _, heq2⟩ := hred.2.1.2.2 (e * s)
      ⟨mul_nonneg he.1.le hs.1, (mul_le_mul_of_nonneg_left hs.2 he.1.le).trans (hTe.trans hr_T)⟩
    have hch := intervalIntegral.integral_comp_mul_left
      (fun θ => heat p (1 * (e * s - θ)) (slow p n g (r_orb.path θ))) he.1.ne' (a := 0) (b := s)
    rw [mul_zero] at hch
    have hmul_ch : ∫ τ in (0 : ℝ)..s, e • heat p (1 * (e * s - e * τ)) (slow p n g (r_orb.path (e * τ))) =
        ∫ θ in (0 : ℝ)..e * s, heat p (1 * (e * s - θ)) (slow p n g (r_orb.path θ)) := by
      rw [intervalIntegral.integral_smul, hch, smul_smul, mul_inv_cancel₀ he.1.ne', one_smul]
    have hp0 : proj n v₀ = v₀ := by
      have h0 : proj n (v 0) = v 0 := (hmv.2.2 0 ⟨le_rfl, hT.le⟩).1
      rwa [hmv.1] at h0
    have hpt : ∀ τ ∈ uIcc 0 s,
        e • heat p (1 * (e * s - e * τ)) (slow p n g (r_orb.path (e * τ))) =
          heat p (e * (s - τ)) (e • slow p n g (r_orb.path (e * τ))) := fun τ hτ => by
      rw [uIcc_of_le hs.1] at hτ
      have ht0 : 0 ≤ e * (s - τ) := mul_nonneg he.1.le (sub_nonneg.mpr hτ.2)
      have heq_t : 1 * (e * s - e * τ) = e * (s - τ) := by ring
      rw [heq_t, ← heatCLM_eq_heat p (e * (s - τ)) ht0, ← heatCLM_eq_heat p (e * (s - τ)) ht0, map_smul]
    rw [heq2, hp0, sub_zero, one_mul, ← hmul_ch]
    exact congrArg (heat p (e * s) v₀ + ·) (intervalIntegral.integral_congr hpt)
  · have h1 : ‖G p n e (u τ) (v τ) - G p n 0 (u τ) (v τ)‖ ≤ ip.C_Ge * e :=
      ip.hG_e_lip n e he_m (u τ) (v τ) (hbd τ hτ).1 (hbd τ hτ).2
    have h2 : ‖G p n 0 (u τ) (v τ) - slow p n g (v τ)‖ ≤ ip.L_G_e * ‖u τ - g.lower (v τ)‖ := by
      have h := ip.hG_lip n 0 ⟨le_rfl, ip.he_safe_pos.le⟩ (u τ) (v τ) (g.lower (v τ)) (v τ)
        (hbd τ hτ).1 (hbd τ hτ).2 (hU_lt τ hτ) (hbd τ hτ).2
      rw [sub_self, norm_zero, max_eq_left (norm_nonneg _)] at h
      exact h
    have hr_d := hred_dom (e * τ) ⟨mul_nonneg he.1.le hτ.1, (mul_le_mul_of_nonneg_left hτ.2 he.1.le).trans hTe⟩
    have hv_d := hon_v τ hτ
    have h3 : ‖slow p n g (v τ) - slow p n g (r_orb.path (e * τ))‖ ≤ L_sl * ‖v τ - r_orb.path (e * τ)‖ :=
      slow_lipschitz_away ip.rp n (by linarith) (by linarith [hb_max, ip.rp.hb_max_one])
        hv_d.1 hr_d.1 hv_d.2.2.1 hr_d.2.2.1 hv_d.2.2.2.1 hr_d.2.2.2.1 hv_d.2.2.2.2 hr_d.2.2.2.2 hv_d.2.1 hr_d.2.1
    rw [show G p n e (u τ) (v τ) - slow p n g (r_orb.path (e * τ)) =
      (G p n e (u τ) (v τ) - G p n 0 (u τ) (v τ)) + (G p n 0 (u τ) (v τ) - slow p n g (v τ)) +
      (slow p n g (v τ) - slow p n g (r_orb.path (e * τ))) by abel]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith only [h1, h2, h3])

/-- Equation (4.2): On `[0, T]` with `e * T ≤ b / 2`, a coupled mild solution relaxes
exponentially to `g.lower ∘ v` and tracks `r_orb.path (e * ·)` up to `O(e)`. -/
theorem strip_bounds {p : Model} (ip : IncomingParams p)
    {b : ℝ} (hb : 0 < b) (hb_max : b < ip.rp.b_max)
    {n : ℕ} {e T : ℝ} {u₀ v₀ : X} {u v : ℝ → X} {r_orb : Contact}
    (hred : reduced p n (buildChart ip.rp.fc n) r_orb v₀)
    (he : e ∈ Ioo 0 ip.e_safe) (hT : 0 < T) (hTe : e * T ≤ b / 2)
    (hmu : mild p n 1 0 (Icc 0 T) u₀ (fun t => F p n e (u t) (v t)) u)
    (hmv : mild p n e 0 (Icc 0 T) v₀ (fun t => e • G p n e (u t) (v t)) v)
    (hbd : ∀ t ∈ Icc 0 T, ‖u t‖ < ip.R_inc ∧ ‖v t‖ < ip.R_inc)
    (hU_lt : ∀ t ∈ Icc 0 T, ‖(buildChart ip.rp.fc n).lower (v t)‖ < ip.R_inc)
    (hon_v : ∀ t ∈ Icc 0 T, onLower p n (buildChart ip.rp.fc n) (v t) ∧
      b / 4 ≤ (buildChart ip.rp.fc n).height (v t) ∧
      ‖v t‖ < ip.rp.V_red ∧ ‖Q (v t)‖ < ip.rp.Z_red ∧
      |(buildChart ip.rp.fc n).low (v t)| < ip.rp.A_red)
    (hred_dom : ∀ θ ∈ Icc 0 (b / 2), onLower p n (buildChart ip.rp.fc n) (r_orb.path θ) ∧
      b / 4 ≤ (buildChart ip.rp.fc n).height (r_orb.path θ) ∧
      ‖r_orb.path θ‖ < ip.rp.V_red ∧ ‖Q (r_orb.path θ)‖ < ip.rp.Z_red ∧
      |(buildChart ip.rp.fc n).low (r_orb.path θ)| < ip.rp.A_red)
    (hr_T : b / 2 ≤ r_orb.T) {M_bU : ℝ} (hM_bU : 0 ≤ M_bU)
    (hw_shift : ∀ t ∈ Icc 0 T,
      let g := buildChart ip.rp.fc n
      let m := -(17 / 10 : ℝ) * Real.sqrt b
      let b_U := duNeg1 ip.rp.fc n (v t) (lapToNeg1 p (v t) + invQCLM p (G p n e (u t) (v t)))
      ‖F p n e (u t) (v t) - F p n 0 (g.lower (v t)) (v t) - m • (u t - g.lower (v t))‖ ≤
        (7 / 10 : ℝ) * Real.sqrt b * ‖u t - g.lower (v t)‖ + ip.C_Fe * e ∧
      ‖b_U‖ ≤ M_bU)
    (hbU_c : ContinuousOn (fun t =>
      duNeg1 ip.rp.fc n (v t) (lapToNeg1 p (v t) + invQCLM p (G p n e (u t) (v t)))) (Icc 0 T)) :
    let g := buildChart ip.rp.fc n
    let C_w := (ip.C_Fe + M_bU) / Real.sqrt b
    let L_sl := ip.rp.C_slow_L / Real.sqrt (b / 4)
    let C_v := Real.exp (L_sl * (b / 2)) *
      ((b / 2) * (ip.C_Ge + ip.L_G_e * C_w) + (ip.L_G_e / Real.sqrt b) * ‖u₀ - g.lower v₀‖)
    ∀ t ∈ Icc 0 T,
      ‖u t - g.lower (v t)‖ ≤ Real.exp (-Real.sqrt b * t) * ‖u₀ - g.lower v₀‖ + C_w * e ∧
      ‖v t - r_orb.path (e * t)‖ ≤ C_v * e := by
  intro g C_w L_sl C_v
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  have hsb4_pos : 0 < Real.sqrt (b / 4) := Real.sqrt_pos.mpr (by linarith)
  have he_m : e ∈ Icc 0 ip.e_safe := ⟨he.1.le, he.2.le⟩
  have hLF : 0 < ip.L_F_e := lt_of_lt_of_le one_pos ip.hL_F_e_ge
  have hLG : 0 < ip.L_G_e := lt_of_lt_of_le one_pos ip.hL_G_e_ge
  let U : ℝ → X := fun t => g.lower (v t)
  let w : ℝ → X := fun t => u t - U t
  let b_U : ℝ → X := fun t => duNeg1 ip.rp.fc n (v t) (lapToNeg1 p (v t) + invQCLM p (G p n e (u t) (v t)))
  let src_w : ℝ → X := fun t => F p n e (u t) (v t) - F p n 0 (U t) (v t) - e • b_U t
  have hv_R : ∀ t ∈ Icc 0 T, ‖v t‖ < ip.rp.fc.fb.gp.R_g := fun t ht => by
    linarith [(hbd t ht).2, ip.hR_inc_le_V, ip.rp.hV_red_le_Vc, ip.rp.fc.hV_eq, ip.rp.fc.fb.hV₀_pos, ip.rp.fc.fb.hV₀_le, ip.rp.fc.fb.gp.hV_le_R]
  have hU_c : ContinuousOn U (Icc 0 T) := fun t ht => by
    have hlow_c : ContinuousAt g.low (v t) :=
      ((hon_v t ht).1.2.2.2.2.2.2 (by linarith [(hon_v t ht).2.1, hb])).2.1.continuousAt
    have hU_pair_c : ContinuousAt (fun q : ℝ × X => g.U q.1 q.2) (g.low (v t), v t) :=
      (contDiffAt_graphU_five hL ip.rp.fc.fb.gp n (g.low (v t)) (hv_R t ht)).continuousAt
    have hcomp_c : ContinuousAt g.lower (v t) :=
      ContinuousAt.comp (g := fun q : ℝ × X => g.U q.1 q.2) (f := fun v' : X => (g.low v', v'))
        hU_pair_c (hlow_c.prodMk continuousAt_id)
    exact hcomp_c.comp_continuousWithinAt (hmv.2.1 t ht)
  have hF_c := contOn_of_lip2 hLF hmu.2.1 hmv.2.1 fun r hr s hs =>
    ip.hF_lip n e he_m _ _ _ _ (hbd r hr).1 (hbd r hr).2 (hbd s hs).1 (hbd s hs).2
  have hF0_c := contOn_of_lip2 hLF hU_c hmv.2.1 fun r hr s hs =>
    ip.hF_lip n 0 ⟨le_rfl, ip.he_safe_pos.le⟩ _ _ _ _ (hU_lt r hr) (hbd r hr).2 (hU_lt s hs) (hbd s hs).2
  have hG_c := contOn_of_lip2 hLG hmu.2.1 hmv.2.1 fun r hr s hs =>
    ip.hG_lip n e he_m _ _ _ _ (hbd r hr).1 (hbd r hr).2 (hbd s hs).1 (hbd s hs).2
  have hU_mild := strip_U_mild ip hb he hT hmu hmv hbd (fun t ht => ⟨(hon_v t ht).1, (hon_v t ht).2.1⟩) hU_c hF0_c hbU_c
  have hw_mild : mild p n 1 0 (Icc 0 T) (u₀ - U 0) src_w w := by
    have hm' := mild_sub hmu hU_mild
    rwa [show (fun r => F p n e (u r) (v r) - (F p n 0 (U r) (v r) + e • b_U r)) = src_w from
      funext fun r => by dsimp only [src_w]; abel] at hm'
  have hw_bd := strip_w_gronwall hb hT he.1 ip.hC_Fe_pos.le hM_bU hw_mild
    ((hF_c.sub hF0_c).sub ((continuous_const_smul e).comp_continuousOn hbU_c))
    fun r hr => by
      have ⟨hs1, hs2⟩ := hw_shift r hr
      rw [show src_w r - (-(17 / 10 : ℝ) * Real.sqrt b) • w r =
        (F p n e (u r) (v r) - F p n 0 (U r) (v r) - (-(17 / 10 : ℝ) * Real.sqrt b) • w r) - e • b_U r by
        dsimp only [src_w]; abel]
      exact (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos he.1]; linarith [mul_le_mul_of_nonneg_left hs2 he.1.le])
  have hw0 : w 0 = u₀ - g.lower v₀ := by simp [w, U, hmu.1, hmv.1]
  have hLsl_pos : 0 < L_sl :=
    div_pos (by rw [ip.rp.hC_slow_L_eq]; have := ip.rp.hL_G_ge; have := ip.rp.fc.fb.gp.hC_v_pos; have := ip.rp.fc.fb.hC_z_pos; positivity) hsb4_pos
  have hr_c : ContinuousOn (fun t => r_orb.path (e * t)) (Icc 0 T) :=
    hred.2.1.2.1.comp (continuous_const.mul continuous_id).continuousOn
      fun t ht => ⟨mul_nonneg he.1.le ht.1, (mul_le_mul_of_nonneg_left ht.2 he.1.le).trans (hTe.trans hr_T)⟩
  have hS_c : ContinuousOn (fun t => slow p n g (r_orb.path (e * t))) (Icc 0 T) :=
    contOn_of_lip2 hLsl_pos hU_c hr_c (f := fun _ v' => slow p n g v') fun r hr s hs => by
      have h1 := hred_dom (e * r) ⟨mul_nonneg he.1.le hr.1, (mul_le_mul_of_nonneg_left hr.2 he.1.le).trans hTe⟩
      have h2 := hred_dom (e * s) ⟨mul_nonneg he.1.le hs.1, (mul_le_mul_of_nonneg_left hs.2 he.1.le).trans hTe⟩
      exact (slow_lipschitz_away ip.rp n (by linarith) (by linarith [hb_max, ip.rp.hb_max_one])
        h1.1 h2.1 h1.2.2.1 h2.2.2.1 h1.2.2.2.1 h2.2.2.2.1 h1.2.2.2.2 h2.2.2.2.2 h1.2.1 h2.2.1).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hLsl_pos.le)
  obtain ⟨hrm, hdv_diff⟩ := strip_slow_mild_and_diff ip hb hb_max hred he hT hTe hmv hbd hU_lt hon_v hred_dom hr_T
  have hw0_eq : ‖u₀ - U 0‖ = ‖u₀ - g.lower v₀‖ := by rw [show U 0 = g.lower v₀ by simp [U, hmv.1]]
  have hw_bd' : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ Real.exp (-Real.sqrt b * t) * ‖w 0‖ + C_w * e := fun t ht => by
    rw [hw0, ← hw0_eq]; exact hw_bd t ht
  have hdv_bd := strip_v_gronwall hb hT he.1 hTe ip.hC_Ge_pos.le hLG.le
    (show 0 ≤ C_w by have := ip.hC_Fe_pos; dsimp only [C_w]; positivity) hLsl_pos
    (r_path := fun t => r_orb.path (e * t)) (G_src := fun t => G p n e (u t) (v t))
    (S_src := fun t => slow p n g (r_orb.path (e * t))) (w := w) (C_w := C_w)
    hmv hr_c hrm hG_c hS_c hw_mild.2.1 hw_bd' hdv_diff
  intro t ht
  refine ⟨?_, ?_⟩
  · have h := hw_bd t ht; rwa [hw0_eq] at h
  · have h := hdv_bd t ht; rwa [hw0] at h

/-! ### 2. Equations (4.6)–(4.8): Unconditional transverse bound `‖y t‖ ≤ K_y * e` -/

private lemma y_gronwall_finish {p : Model} {t₀ T C_0 C_y e : ℝ} {y f_yc : ℝ → X}
    (ht₀T : t₀ ≤ T) (he : 0 < e) (_hC_0 : 0 ≤ C_0) (_hC_y : 0 ≤ C_y) (hμ1 : 0 < μ p 1)
    (hy_c : ContinuousOn y (Icc t₀ T))
    (hf_meas : AEStronglyMeasurable f_yc (volume.restrict (Icc t₀ T)))
    {M_f : ℝ} (hf_bd : ∀ r ∈ Icc t₀ T, ‖f_yc r‖ ≤ M_f)
    (hy0 : ‖y t₀‖ ≤ C_0 * e)
    (hQy : ∀ r ∈ Icc t₀ T, Q (y r) = y r)
    (hQfy : ∀ r ∈ Ioo t₀ T, Q (f_yc r) = f_yc r)
    (hfy_lip : ∀ r ∈ Ioo t₀ T, ‖f_yc r‖ ≤ (μ p 1 / 2) * ‖y r‖ + C_y * e)
    (hduh : ∀ t ∈ Icc t₀ T, y t = heat p (t - t₀) (y t₀) + ∫ r in t₀..t, heat p (t - r) (f_yc r)) :
    ∀ t ∈ Icc t₀ T, ‖y t‖ ≤ max C_0 (2 * C_y / μ p 1) * e := by
  set K_y := max C_0 (2 * C_y / μ p 1)
  have hgr := gronwall_forcing_exp (u := fun t => Real.exp (μ p 1 * t) * ‖y t‖)
    (g := fun s => Real.exp (μ p 1 * s) * (C_y * e))
    (a := t₀) (b := T) (A := Real.exp (μ p 1 * t₀) * ‖y t₀‖) (K := μ p 1 / 2)
    ht₀T (by positivity)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hy_c.norm)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul continuousOn_const)
    fun t ht => by
      have htri : ‖y t‖ ≤ Real.exp (-μ p 1 * (t - t₀)) * ‖y t₀‖ +
          ∫ r in t₀..t, Real.exp (-μ p 1 * (t - r)) * ((μ p 1 / 2) * ‖y r‖ + C_y * e) := by
        rw [hduh t ht]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [← hQy t₀ (left_mem_Icc.mpr ht₀T)]; exact norm_heat_Q_le p (sub_nonneg.mpr ht.1) _
        · refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
          rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
            ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
            ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
          have hpair : AEStronglyMeasurable (fun r => (t - r, f_yc r)) (volume.restrict (Ioo t₀ t)) :=
            ((continuous_const (y := t)).sub continuous_id).aestronglyMeasurable.prodMk
              (hf_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl))
          have hms : AEStronglyMeasurable (fun r => heat p (t - r) (f_yc r)) (volume.restrict (Ioo t₀ t)) :=
            ((continuous_heat_max p).comp_aestronglyMeasurable hpair).congr
              ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
                dsimp only [Function.comp_def]; rw [max_eq_left (sub_nonneg.mpr hr.2.le)])
          have hIl : IntegrableOn (fun r => ‖heat p (t - r) (f_yc r)‖) (Ioo t₀ t) volume :=
            (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M_f)).mono' hms.norm
              ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
                exact (norm_heat_le p (sub_nonneg.mpr hr.2.le) _).trans (hf_bd r ⟨hr.1.le, hr.2.le.trans ht.2⟩))
          have hIr : IntegrableOn (fun r => Real.exp (-μ p 1 * (t - r)) * ((μ p 1 / 2) * ‖y r‖ + C_y * e)) (Ioo t₀ t) volume :=
            (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
              ((continuousOn_const.mul (hy_c.mono (Icc_subset_Icc_right ht.2)).norm).add continuousOn_const)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
          refine setIntegral_mono_on hIl hIr measurableSet_Ioo fun r hr => ?_
          have hro : r ∈ Ioo t₀ T := ⟨hr.1, lt_of_lt_of_le hr.2 ht.2⟩
          rw [← hQfy r hro]
          exact (norm_heat_Q_le p (sub_nonneg.mpr hr.2.le) _).trans
            (mul_le_mul_of_nonneg_left (by rw [hQfy r hro]; exact hfy_lip r hro) (Real.exp_pos _).le)
      have hmul := mul_le_mul_of_nonneg_left htri (Real.exp_pos (μ p 1 * t)).le
      rw [mul_add, ← mul_assoc, ← Real.exp_add, show μ p 1 * t + -μ p 1 * (t - t₀) = μ p 1 * t₀ by ring,
        ← intervalIntegral.integral_const_mul] at hmul
      have hi1 : IntervalIntegrable (fun r => Real.exp (μ p 1 * r) * (C_y * e)) volume t₀ t :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (continuousOn_const (c := C_y * e))).intervalIntegrable_of_Icc ht.1
      have hi2 : IntervalIntegrable (fun r => (μ p 1 / 2) * (Real.exp (μ p 1 * r) * ‖y r‖)) volume t₀ t :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hy_c.mono (Icc_subset_Icc_right ht.2)).norm).const_mul (μ p 1 / 2)).intervalIntegrable_of_Icc ht.1
      have hint : ∫ r in t₀..t, Real.exp (μ p 1 * t) * (Real.exp (-μ p 1 * (t - r)) * ((μ p 1 / 2) * ‖y r‖ + C_y * e)) =
          (∫ r in t₀..t, Real.exp (μ p 1 * r) * (C_y * e)) +
            (μ p 1 / 2) * ∫ r in t₀..t, Real.exp (μ p 1 * r) * ‖y r‖ := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
        exact intervalIntegral.integral_congr fun r _ => by
          rw [← mul_assoc, ← Real.exp_add, show μ p 1 * t + -μ p 1 * (t - r) = μ p 1 * r by ring]; ring
      linarith only [hmul, hint]
  intro t ht
  have h1 := mul_le_mul_of_nonneg_left (hgr t ht) (Real.exp_pos (-μ p 1 * t)).le
  rw [← mul_assoc, ← Real.exp_add, show -μ p 1 * t + μ p 1 * t = 0 by ring, Real.exp_zero, one_mul,
    mul_add, ← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add,
    ← intervalIntegral.integral_const_mul,
    show -μ p 1 * t + (μ p 1 / 2) * (t - t₀) + μ p 1 * t₀ = -(μ p 1 / 2) * (t - t₀) by ring] at h1
  have hI_eq : ∫ s in t₀..t, Real.exp (-μ p 1 * t) * (Real.exp ((μ p 1 / 2) * (t - s)) *
      (Real.exp (μ p 1 * s) * (C_y * e))) =
      (1 - Real.exp (-(μ p 1 / 2) * (t - t₀))) * ((2 * C_y / μ p 1) * e) := by
    have heq_f : ∀ s, Real.exp (-μ p 1 * t) * (Real.exp ((μ p 1 / 2) * (t - s)) *
        (Real.exp (μ p 1 * s) * (C_y * e))) = (C_y * e) * Real.exp (-(μ p 1 / 2) * (t - s)) := fun s => by
      calc _ = (C_y * e) * (Real.exp (-μ p 1 * t) * Real.exp ((μ p 1 / 2) * (t - s)) * Real.exp (μ p 1 * s)) := by ring
        _ = (C_y * e) * Real.exp (-μ p 1 * t + (μ p 1 / 2) * (t - s) + μ p 1 * s) := by rw [← Real.exp_add, ← Real.exp_add]
        _ = _ := by congr 2; ring
    simp_rw [heq_f, intervalIntegral.integral_const_mul]
    have hch := intervalIntegral.integral_comp_sub_left (fun r => Real.exp (-(μ p 1 / 2) * r)) t (a := t₀) (b := t)
    rw [sub_self] at hch; rw [hch]
    have hd : ∀ r ∈ uIcc (0 : ℝ) (t - t₀), HasDerivAt (fun x => -Real.exp (-(μ p 1 / 2) * x) / (μ p 1 / 2))
        (Real.exp (-(μ p 1 / 2) * r)) r := fun r _ =>
      ((((hasDerivAt_id r).const_mul (-(μ p 1 / 2))).exp).neg.div_const (μ p 1 / 2)).congr_deriv
        (by dsimp only [id_eq]; field_simp [hμ1.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]; field_simp [hμ1.ne']; ring
  rw [hI_eq] at h1
  have h1_nn : 0 ≤ 1 - Real.exp (-(μ p 1 / 2) * (t - t₀)) := by
    linarith [Real.exp_le_one_iff.mpr (by nlinarith [hμ1, ht.1] : -(μ p 1 / 2) * (t - t₀) ≤ 0)]
  calc ‖y t‖ ≤ Real.exp (-(μ p 1 / 2) * (t - t₀)) * (K_y * e) +
        (1 - Real.exp (-(μ p 1 / 2) * (t - t₀))) * (K_y * e) :=
        h1.trans (add_le_add
          (mul_le_mul_of_nonneg_left (hy0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)) (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le) h1_nn))
    _ = K_y * e := by ring

private lemma y_V_meas {t₀ T e : ℝ} {v : ℝ → X} {V_fn : ℝ → X}
    (ht₀_2 : 2 ≤ t₀) (he : 0 < e) (hv_c : ContinuousOn v (Icc 0 T))
    (hV_d : ∀ r ∈ Ioo t₀ T, HasDerivAt v (e • V_fn r) r) :
    AEStronglyMeasurable V_fn (volume.restrict (Icc t₀ T)) := by
  have hmeas_oo : AEStronglyMeasurable V_fn (volume.restrict (Ioo t₀ T)) := by
    let f_k : ℕ → ℝ → X := fun k r => (e⁻¹ * ((k + 1 : ℕ) : ℝ)) • (v (min T (r + 1 / ((k + 1 : ℕ) : ℝ))) - v r)
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := f_k) (fun k => ?_) ?_
    · have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      have hmin_c : ContinuousOn (fun r => min T (r + 1 / ((k + 1 : ℕ) : ℝ))) (Ioo t₀ T) :=
        (continuous_const.min (continuous_id.add continuous_const)).continuousOn
      have hv1 : ContinuousOn (fun r => v (min T (r + 1 / ((k + 1 : ℕ) : ℝ)))) (Ioo t₀ T) :=
        hv_c.comp hmin_c
          fun r hr => ⟨le_min (by linarith [hr.1, ht₀_2, hr.2]) (by linarith [hr.1, ht₀_2, hpos]), min_le_left _ _⟩
      exact ((continuous_const_smul _).comp_continuousOn
        (hv1.sub (hv_c.mono fun r hr => ⟨by linarith [hr.1, ht₀_2], hr.2.le⟩))).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hne : ∀ k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≠ 0 :=
        fun k => one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
      have h1 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) • (v (r + 1 / ((k + 1 : ℕ) : ℝ)) - v r)) atTop (𝓝 (e • V_fn r)) := by
        have ht0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have ht_in : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (ht0.congr fun k => by push_cast; rfl) (Eventually.of_forall hne)
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp (hV_d r hr)).comp ht_in
        refine hs.congr fun k => ?_
        dsimp only [Function.comp_def]
        rw [one_div, inv_inv]
      have hlim := h1.const_smul e⁻¹
      rw [smul_smul, inv_mul_cancel₀ he.ne', one_smul] at hlim
      refine hlim.congr' ?_
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / (T - r))
      filter_upwards [Filter.eventually_ge_atTop K] with k hk
      have hle : r + 1 / ((k + 1 : ℕ) : ℝ) ≤ T := by
        have hlt_k : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
        have hk_gt : 1 / (T - r) < ((k + 1 : ℕ) : ℝ) := by linarith only [hK, Nat.cast_le (α := ℝ).mpr hk, hlt_k]
        have htr : 0 < T - r := sub_pos.mpr hr.2
        have : 1 / ((k + 1 : ℕ) : ℝ) < T - r :=
          (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ htr).mp hk_gt])
        linarith
      dsimp only [f_k]; rw [min_eq_right hle, smul_smul]
  rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]

private lemma y_forcing_bound {p : Model} (ip : IncomingParams p) {b : ℝ} (n : ℕ)
    {e C_V : ℝ} {u_r v_r V_r : X} (he_pos : 0 < e) (he_safe : e ∈ Icc 0 ip.e_safe)
    (hu_lt : ‖u_r‖ < ip.R_inc) (hv_lt : ‖v_r‖ < ip.R_inc)
    (hU_lt : ‖(buildChart ip.rp.fc n).U (avg u_r) v_r‖ < ip.R_inc)
    (hv_R : ‖v_r‖ < ip.rp.fc.fb.gp.R_g) (hV_bd : ‖V_r‖ ≤ C_V * (1 + 4 / b)) :
    let g := buildChart ip.rp.fc n
    let hL := ip.rp.fc.fb.hL
    let gp := ip.rp.fc.fb.gp
    let y_r := u_r - g.U (avg u_r) v_r
    let C_y := (5 / 4 : ℝ) * ip.C_Fe + gp.C_v * C_V * (1 + 4 / b)
    ‖Q (F p n e u_r v_r - F p n 0 (g.U (avg u_r) v_r) v_r) -
      avg (F p n e u_r v_r - F p n 0 (g.U (avg u_r) v_r) v_r) •
        deriv (fun a => graphFluct p hL gp n a v_r) (avg u_r) -
      e • fderiv ℝ (fun v' => graphFluct p hL gp n (avg u_r) v') v_r V_r‖ ≤
      (μ p 1 / 2) * ‖y_r‖ + C_y * e := by
  intro g hL gp y_r C_y
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hy_avg : avg y_r = 0 := by
    have : y_r = Q u_r - graphFluct p hL gp n (avg u_r) v_r := by
      change u_r - (flat (avg u_r) + _) = (u_r - flat (avg u_r)) - _; abel
    rw [this]; change avgCLM (Q u_r - _) = 0; rw [map_sub]
    change avg (Q u_r) - avg (graphFluct p hL gp n (avg u_r) v_r) = 0
    rw [show avg (Q u_r) = 0 by simp [Q, avg, flat_apply], avg_graphFluct hL gp n (avg u_r) hv_R, sub_self]
  have hfl_v_bd : ‖fderiv ℝ (fun v' => graphFluct p hL gp n (avg u_r) v') v_r‖ ≤ gp.C_v := by
    have hfl_d : DifferentiableAt ℝ (fun v' : X => graphFluct p hL gp n (avg u_r) v') v_r :=
      ((contDiffAt_graphFluct_five hL gp n (avg u_r) hv_R).differentiableAt (by norm_num)).comp
        (g := fun q : ℝ × X => graphFluct p hL gp n q.1 q.2) (f := fun v' : X => (avg u_r, v'))
        v_r ((differentiableAt_const _).prodMk differentiableAt_id)
    have hev_lip : ∀ᶠ v' in 𝓝 v_r,
        ‖graphFluct p hL gp n (avg u_r) v' - graphFluct p hL gp n (avg u_r) v_r‖ ≤ gp.C_v * ‖v' - v_r‖ := by
      filter_upwards [(continuous_norm.continuousAt (x := v_r)).eventually (gt_mem_nhds hv_R)] with v' hv'
      exact graphFluct_lipschitz_v hL gp n (avg u_r) hv' hv_R
    exact norm_fderiv_le_of_local_lip gp.hC_v_pos.le hfl_d hev_lip
  have hsplit : F p n e u_r v_r - F p n 0 (g.U (avg u_r) v_r) v_r =
      (F p n e u_r v_r - F p n 0 u_r v_r) + (F p n 0 u_r v_r - F p n 0 (g.U (avg u_r) v_r) v_r) := by abel
  have hfe := ip.hF_e_lip n e he_safe u_r v_r hu_lt hv_lt
  have hQ_lip : ‖Q (F p n 0 u_r v_r - F p n 0 (g.U (avg u_r) v_r) v_r)‖ ≤ (μ p 1 / 4) * ‖y_r‖ := by
    have h := ip.hQ_F_u_lip n 0 ⟨le_rfl, ip.he_safe_pos.le⟩ u_r (g.U (avg u_r) v_r) v_r
      hu_lt hU_lt hv_lt (avg_graphU hL gp n (avg u_r) hv_R).symm
    rwa [show Q u_r - Q (g.U (avg u_r) v_r) = y_r by
      rw [← QCLM_eq_Q, ← QCLM_eq_Q, ← map_sub, QCLM_eq_Q]
      change Q y_r = y_r; simp [Q, hy_avg, flat_zero]] at h
  have ht1 : ‖Q (F p n e u_r v_r - F p n 0 (g.U (avg u_r) v_r) v_r)‖ ≤ ip.C_Fe * e + (μ p 1 / 4) * ‖y_r‖ := by
    rw [hsplit, ← QCLM_eq_Q, map_add, QCLM_eq_Q, QCLM_eq_Q]
    exact (norm_add_le _ _).trans (add_le_add ((norm_Q_le _).trans hfe) hQ_lip)
  have ht2 : |avg (F p n e u_r v_r - F p n 0 (g.U (avg u_r) v_r) v_r)| *
      ‖deriv (fun a => graphFluct p hL gp n a v_r) (avg u_r)‖ ≤ (1 / 4 : ℝ) * ip.C_Fe * e + (μ p 1 / 32) * ‖y_r‖ := by
    have hav : |avg (F p n e u_r v_r - F p n 0 (g.U (avg u_r) v_r) v_r)| ≤ ip.C_Fe * e + (μ p 1 / 8) * ‖y_r‖ := by
      rw [hsplit]
      have hadd : avg ((F p n e u_r v_r - F p n 0 u_r v_r) + (F p n 0 u_r v_r - F p n 0 (g.U (avg u_r) v_r) v_r)) =
          avg (F p n e u_r v_r - F p n 0 u_r v_r) + avg (F p n 0 u_r v_r - F p n 0 (g.U (avg u_r) v_r) v_r) :=
        rfl
      rw [hadd]
      exact (abs_add_le _ _).trans (add_le_add ((lp.norm_apply_le_norm (by simp) _ 0).trans hfe)
        (abs_avg_F_sub_le ip n hu_lt hU_lt hv_lt))
    have hav_nn : 0 ≤ ip.C_Fe * e + (μ p 1 / 8) * ‖y_r‖ :=
      add_nonneg (mul_nonneg ip.hC_Fe_pos.le he_pos.le) (mul_nonneg (div_nonneg hμ1.le (by norm_num)) (norm_nonneg y_r))
    exact (mul_le_mul hav (norm_deriv_graphFluct_a_le hL gp n (avg u_r) hv_R) (norm_nonneg _) hav_nn).trans_eq (by ring)
  have ht3 : e * ‖fderiv ℝ (fun v' => graphFluct p hL gp n (avg u_r) v') v_r V_r‖ ≤
      gp.C_v * C_V * (1 + 4 / b) * e :=
    (mul_le_mul_of_nonneg_left (((fderiv ℝ _ _).le_opNorm _).trans
      (mul_le_mul hfl_v_bd hV_bd (norm_nonneg _) gp.hC_v_pos.le)) he_pos.le).trans_eq (by ring)
  have htri :
      ‖Q (F p n e u_r v_r - F p n 0 (g.U (avg u_r) v_r) v_r) -
        avg (F p n e u_r v_r - F p n 0 (g.U (avg u_r) v_r) v_r) •
          deriv (fun a => graphFluct p hL gp n a v_r) (avg u_r) -
        e • fderiv ℝ (fun v' => graphFluct p hL gp n (avg u_r) v') v_r V_r‖ ≤
      ‖Q (F p n e u_r v_r - F p n 0 (g.U (avg u_r) v_r) v_r)‖ +
        |avg (F p n e u_r v_r - F p n 0 (g.U (avg u_r) v_r) v_r)| *
          ‖deriv (fun a => graphFluct p hL gp n a v_r) (avg u_r)‖ +
        e * ‖fderiv ℝ (fun v' => graphFluct p hL gp n (avg u_r) v') v_r V_r‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos he_pos]
  exact htri.trans (by dsimp only [C_y]; nlinarith [hμ1, norm_nonneg y_r])

private lemma y_forcing_deriv_and_Q {p : Model} (ip : IncomingParams p) (n : ℕ)
    {e t₀ T : ℝ} {u₀ : X} {u v V_fn : ℝ → X}
    (hmu : mild p n 1 0 (Icc 0 T) u₀ (fun r => F p n e (u r) (v r)) u)
    (hF_c : ContinuousOn (fun r => F p n e (u r) (v r)) (Icc 0 T))
    (ht₀_2 : 2 ≤ t₀) (ha_bd : ∀ r ∈ Icc t₀ T, |avg (u r)| < ip.rp.fc.fb.gp.A_g)
    (hv_R : ∀ r ∈ Icc 0 T, ‖v r‖ < ip.rp.fc.fb.gp.R_g)
    (hv_Vg : ∀ r ∈ Icc 0 T, ‖v r‖ < ip.rp.fc.fb.gp.V_g)
    (hV_d : ∀ r ∈ Ioo t₀ T, HasDerivAt v (e • V_fn r) r) :
    let g := buildChart ip.rp.fc n
    let hL := ip.rp.fc.fb.hL
    let gp := ip.rp.fc.fb.gp
    let y : ℝ → X := fun r => u r - g.U (avg (u r)) (v r)
    let f_y : ℝ → X := fun r =>
      Q (F p n e (u r) (v r) - F p n 0 (g.U (avg (u r)) (v r)) (v r)) -
        avg (F p n e (u r) (v r) - F p n 0 (g.U (avg (u r)) (v r)) (v r)) •
          deriv (fun a => graphFluct p hL gp n a (v r)) (avg (u r)) -
        e • fderiv ℝ (fun v' => graphFluct p hL gp n (avg (u r)) v') (v r) (V_fn r)
    (∀ r ∈ Ioo t₀ T, ∀ j : ℕ, HasDerivAt (fun s => y s j) (-μ p j * y r j + f_y r j) r) ∧
    (∀ r ∈ Ioo t₀ T, Q (f_y r) = f_y r) := by
  intro g hL gp y f_y
  refine ⟨fun r hr j => ?_, fun r hr => ?_⟩
  · have hr0 : r ∈ Ioo 0 T := ⟨by linarith [hr.1, ht₀_2], hr.2⟩
    have hrT : r ∈ Icc 0 T := ⟨hr0.1.le, hr0.2.le⟩
    have hfl_cd := contDiffAt_graphFluct_five hL gp n (avg (u r)) (hv_R r hrT)
    have hfl_fd := (hfl_cd.differentiableAt (by norm_num)).hasFDerivAt
    have ha_d := hasDerivAt_avg_mild zero_le_one hmu hF_c hr0
    have hfl_d : HasDerivAt (fun s => graphFluct p hL gp n (avg (u s)) (v s))
        (avg (F p n e (u r) (v r)) • deriv (fun a => graphFluct p hL gp n a (v r)) (avg (u r)) +
          e • fderiv ℝ (fun v' => graphFluct p hL gp n (avg (u r)) v') (v r) (V_fn r)) r := by
      have hcomp := HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × X => graphFluct p hL gp n q.1 q.2)
        r hfl_fd (ha_d.prodMk (hV_d r hr))
      refine hcomp.congr_deriv ?_
      have hd1 : deriv (fun a => graphFluct p hL gp n a (v r)) (avg (u r)) =
          fderiv ℝ (fun q : ℝ × X => graphFluct p hL gp n q.1 q.2) (avg (u r), v r) (1, 0) :=
        (HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × X => graphFluct p hL gp n q.1 q.2)
          (avg (u r)) hfl_fd ((hasDerivAt_id (avg (u r))).prodMk (hasDerivAt_const (avg (u r)) (v r)))).deriv
      have hd2 := (HasFDerivAt.comp (g := fun q : ℝ × X => graphFluct p hL gp n q.1 q.2)
        (f := fun v' : X => (avg (u r), v')) (v r) hfl_fd
        ((hasFDerivAt_const (avg (u r)) (v r)).prodMk (hasFDerivAt_id (v r)))).fderiv
      have hv_eq : (avg (F p n e (u r) (v r)), e • V_fn r) =
          avg (F p n e (u r) (v r)) • ((1 : ℝ), (0 : X)) + e • ((0 : ℝ), V_fn r) := by simp
      have h2_app : fderiv ℝ (fun v' => graphFluct p hL gp n (avg (u r)) v') (v r) (V_fn r) =
          fderiv ℝ (fun q : ℝ × X => graphFluct p hL gp n q.1 q.2) (avg (u r), v r) (0, V_fn r) := by
        have := congrArg (fun L : X →L[ℝ] X => L (V_fn r)) hd2
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          zero_apply, ContinuousLinearMap.id_apply] using this
      rw [hv_eq, map_add, map_smul, map_smul, ← hd1, ← h2_app]
    have hinv := invariantAt_of_fluct_eq hL gp n g rfl (ha_bd r ⟨hr.1.le, hr.2.le⟩) (hv_Vg r hrT)
    have hlp := hinv.2.2.2.2.2 j
    have hflat_d : HasDerivAt (fun s => flat (avg (u s))) (flat (avg (F p n e (u r) (v r)))) r :=
      Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt r ha_d
    have hfj := (coordCLM j).hasFDerivAt.comp_hasDerivAt r (hflat_d.add hfl_d)
    have hUa_eq : deriv (fun b => g.U b (v r)) (avg (u r)) =
        flat 1 + deriv (fun a => graphFluct p hL gp n a (v r)) (avg (u r)) := by
      have hd_fl := (DifferentiableAt.comp (g := fun q : ℝ × X => graphFluct p hL gp n q.1 q.2)
        (f := fun a : ℝ => (a, v r)) (avg (u r)) (hfl_cd.differentiableAt (by norm_num))
        (differentiableAt_id.prodMk (differentiableAt_const _))).hasDerivAt
      have hd_flat : HasDerivAt flat (flat 1) (avg (u r)) :=
        Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt (avg (u r)) (hasDerivAt_id (avg (u r)))
      exact (hd_flat.add hd_fl).deriv
    refine ((hasDerivAt_coord_mild hmu hF_c hr0 j).sub hfj).congr_deriv ?_
    have hav_sub : avg (F p n e (u r) (v r) - F p n 0 (g.U (avg (u r)) (v r)) (v r)) =
        avg (F p n e (u r) (v r)) - avg (F p n 0 (g.U (avg (u r)) (v r)) (v r)) := rfl
    rw [hUa_eq] at hlp
    change -μ p j * u r j + F p n e (u r) (v r) j -
        (flat (avg (F p n e (u r) (v r))) j +
          (avg (F p n e (u r) (v r)) * deriv (fun a => graphFluct p hL gp n a (v r)) (avg (u r)) j +
            e * fderiv ℝ (fun v' => graphFluct p hL gp n (avg (u r)) v') (v r) (V_fn r) j)) =
      -μ p j * (u r j - g.U (avg (u r)) (v r) j) +
        (Q (F p n e (u r) (v r) - F p n 0 (g.U (avg (u r)) (v r)) (v r)) j -
          avg (F p n e (u r) (v r) - F p n 0 (g.U (avg (u r)) (v r)) (v r)) *
            deriv (fun a => graphFluct p hL gp n a (v r)) (avg (u r)) j -
          e * fderiv ℝ (fun v' => graphFluct p hL gp n (avg (u r)) v') (v r) (V_fn r) j)
    rw [hav_sub]
    change avg (F p n 0 (g.U (avg (u r)) (v r)) (v r)) *
        (flat 1 j + deriv (fun a => graphFluct p hL gp n a (v r)) (avg (u r)) j) -
        F p n 0 (g.U (avg (u r)) (v r)) (v r) j =
      -μ p j * g.U (avg (u r)) (v r) j at hlp
    simp only [Q_apply, flat_apply, lp.coeFn_sub, Pi.sub_apply] at hlp ⊢
    by_cases hj : j = 0
    · subst hj
      have hfl0 : deriv (fun a => graphFluct p hL gp n a (v r)) (avg (u r)) 0 = 0 := by
        have hd_fl := (DifferentiableAt.comp (g := fun q : ℝ × X => graphFluct p hL gp n q.1 q.2)
          (f := fun a : ℝ => (a, v r)) (avg (u r)) (hfl_cd.differentiableAt (by norm_num))
          (differentiableAt_id.prodMk (differentiableAt_const _))).hasDerivAt
        have hd := (avgCLM.hasFDerivAt.comp_hasDerivAt (avg (u r)) hd_fl).deriv
        have hconst : (fun x : ℝ => avgCLM (graphFluct p hL gp n x (v r))) = fun _ => 0 :=
          funext fun a => avg_graphFluct hL gp n a (hv_R r hrT)
        change deriv (fun x : ℝ => avgCLM (graphFluct p hL gp n x (v r))) (avg (u r)) =
          deriv (fun a => graphFluct p hL gp n a (v r)) (avg (u r)) 0 at hd
        rw [hconst, deriv_const] at hd; exact hd.symm
      simp only [mu_zero, hfl0, ite_true] at hlp ⊢
      change -(0 : ℝ) * u r 0 + avg (F p n e (u r) (v r)) - (avg (F p n e (u r) (v r)) + (avg (F p n e (u r) (v r)) * 0 + _)) = _
      ring
    · simp only [ite_eq_right hj] at hlp ⊢
      linarith
  · have hrT : r ∈ Icc 0 T := ⟨by linarith [hr.1, ht₀_2], hr.2.le⟩
    have h0 : avg (f_y r) = 0 := by
      have h1 : avg (Q (F p n e (u r) (v r) - F p n 0 (g.U (avg (u r)) (v r)) (v r))) = 0 := by simp [Q, avg, flat_apply]
      have h2 : avg (deriv (fun a => graphFluct p hL gp n a (v r)) (avg (u r))) = 0 := by
        have hcd := (DifferentiableAt.comp (g := fun q : ℝ × X => graphFluct p hL gp n q.1 q.2)
          (f := fun a : ℝ => (a, v r)) (avg (u r))
          ((contDiffAt_graphFluct_five hL gp n (avg (u r)) (hv_R r hrT)).differentiableAt (by norm_num))
          (differentiableAt_id.prodMk (differentiableAt_const _))).hasDerivAt
        have hd := (avgCLM.hasFDerivAt.comp_hasDerivAt (l := avgCLM) (avg (u r)) hcd).deriv
        have hconst : (fun x : ℝ => avgCLM (graphFluct p hL gp n x (v r))) = fun _ => 0 :=
          funext fun a => avg_graphFluct hL gp n a (hv_R r hrT)
        change deriv (fun x : ℝ => avgCLM (graphFluct p hL gp n x (v r))) (avg (u r)) =
          avgCLM (deriv (fun a => graphFluct p hL gp n a (v r)) (avg (u r))) at hd
        rw [hconst, deriv_const] at hd; exact hd.symm
      have h3 : avg (fderiv ℝ (fun v' => graphFluct p hL gp n (avg (u r)) v') (v r) (V_fn r)) = 0 := by
        have hcd := (DifferentiableAt.comp (g := fun q : ℝ × X => graphFluct p hL gp n q.1 q.2)
          (f := fun v' : X => (avg (u r), v')) (v r)
          ((contDiffAt_graphFluct_five hL gp n (avg (u r)) (hv_R r hrT)).differentiableAt (by norm_num))
          ((differentiableAt_const _).prodMk differentiableAt_id)).hasFDerivAt
        have hev : (fun v' : X => avgCLM (graphFluct p hL gp n (avg (u r)) v')) =ᶠ[𝓝 (v r)] fun _ => 0 := by
          filter_upwards [(continuous_norm.continuousAt (x := v r)).eventually (gt_mem_nhds (hv_R r hrT))] with v' hv'
          exact avg_graphFluct hL gp n (avg (u r)) hv'
        have hu : avgCLM.comp (fderiv ℝ (fun v' => graphFluct p hL gp n (avg (u r)) v') (v r)) = 0 :=
          ((avgCLM.hasFDerivAt.comp (v r) hcd).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const (0 : ℝ) (v r))
        have h3_eq : avg (fderiv ℝ (fun v' => graphFluct p hL gp n (avg (u r)) v') (v r) (V_fn r)) =
            (avgCLM.comp (fderiv ℝ (fun v' => graphFluct p hL gp n (avg (u r)) v') (v r))) (V_fn r) := rfl
        rw [h3_eq, hu, zero_apply]
      dsimp only [f_y]; rw [show avg (Q _ - _ - _) = avgCLM (Q _ - _ - _) from rfl]
      simp only [map_sub, map_smul, smul_eq_mul]
      change avg (Q _) - _ * avg _ - e * avg _ = 0; rw [h1, h2, h3]; ring
    simp [Q, h0, flat_zero]

private lemma y_forcing_meas {p : Model} (ip : IncomingParams p) (n : ℕ)
    {e t₀ T : ℝ} {u v V_fn : ℝ → X}
    (hsub_I : Icc t₀ T ⊆ Icc 0 T)
    (hu_c : ContinuousOn u (Icc t₀ T)) (hv_c : ContinuousOn v (Icc t₀ T))
    (hdiff_c : ContinuousOn (fun r => F p n e (u r) (v r) - F p n 0 ((buildChart ip.rp.fc n).U (avg (u r)) (v r)) (v r)) (Icc t₀ T))
    (hv_R : ∀ r ∈ Icc 0 T, ‖v r‖ < ip.rp.fc.fb.gp.R_g)
    (hV_meas : AEStronglyMeasurable V_fn (volume.restrict (Icc t₀ T))) :
    let g := buildChart ip.rp.fc n
    let hL := ip.rp.fc.fb.hL
    let gp := ip.rp.fc.fb.gp
    AEStronglyMeasurable (fun r => if r ∈ Ioo t₀ T then
      Q (F p n e (u r) (v r) - F p n 0 (g.U (avg (u r)) (v r)) (v r)) -
        avg (F p n e (u r) (v r) - F p n 0 (g.U (avg (u r)) (v r)) (v r)) •
          deriv (fun a => graphFluct p hL gp n a (v r)) (avg (u r)) -
        e • fderiv ℝ (fun v' => graphFluct p hL gp n (avg (u r)) v') (v r) (V_fn r)
      else 0) (volume.restrict (Icc t₀ T)) := by
  intro g hL gp
  have h1 : ContinuousOn (fun r => Q (F p n e (u r) (v r) - F p n 0 (g.U (avg (u r)) (v r)) (v r))) (Icc t₀ T) :=
    (QCLM.continuous.comp_continuousOn hdiff_c).congr fun r _ => (QCLM_eq_Q _).symm
  have ha_c : ContinuousOn (fun r => avg (u r)) (Icc t₀ T) := avgCLM.continuous.comp_continuousOn hu_c
  have hpair_c : ContinuousOn (fun r => (avg (u r), v r)) (Icc t₀ T) := ha_c.prodMk hv_c
  have hfd_c : ContinuousOn (fun r => fderiv ℝ (fun q : ℝ × X => graphFluct p hL gp n q.1 q.2) (avg (u r), v r)) (Icc t₀ T) :=
    fun r hr =>
      ContinuousAt.comp_continuousWithinAt
        (g := fun q : ℝ × X => fderiv ℝ (fun z : ℝ × X => graphFluct p hL gp n z.1 z.2) q)
        (f := fun s : ℝ => (avg (u s), v s))
        (((contDiffAt_graphFluct_five hL gp n (avg (u r)) (hv_R r (hsub_I hr))).fderiv_right
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 5)).continuousAt)
        (hpair_c r hr)
  have hd_c : ContinuousOn (fun r => deriv (fun a => graphFluct p hL gp n a (v r)) (avg (u r))) (Icc t₀ T) := by
    have h1' : ContinuousOn (fun r => fderiv ℝ (fun q : ℝ × X => graphFluct p hL gp n q.1 q.2) (avg (u r), v r) (1, 0)) (Icc t₀ T) :=
      hfd_c.clm_apply continuousOn_const
    refine h1'.congr fun s hs => ?_
    exact (HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × X => graphFluct p hL gp n q.1 q.2)
      (avg (u s)) ((contDiffAt_graphFluct_five hL gp n (avg (u s)) (hv_R s (hsub_I hs))).differentiableAt (by norm_num)).hasFDerivAt
      ((hasDerivAt_id (avg (u s))).prodMk (hasDerivAt_const (avg (u s)) (v s)))).deriv
  have h2 : ContinuousOn (fun r => avg (F p n e (u r) (v r) - F p n 0 (g.U (avg (u r)) (v r)) (v r)) •
      deriv (fun a => graphFluct p hL gp n a (v r)) (avg (u r))) (Icc t₀ T) :=
    continuous_smul.comp_continuousOn ((avgCLM.continuous.comp_continuousOn hdiff_c).prodMk hd_c)
  have h3 : AEStronglyMeasurable (fun r => e • fderiv ℝ (fun v' => graphFluct p hL gp n (avg (u r)) v') (v r) (V_fn r))
      (volume.restrict (Icc t₀ T)) := by
    let F_app : ℝ → X := fun r => fderiv ℝ (fun q : ℝ × X => graphFluct p hL gp n q.1 q.2) (avg (u r), v r) (0, V_fn r)
    have hmeas : AEStronglyMeasurable (fun r => e • F_app r) (volume.restrict (Icc t₀ T)) :=
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hfd_c.aestronglyMeasurable measurableSet_Icc).prodMk (aestronglyMeasurable_const.prodMk hV_meas))).const_smul e
    exact hmeas.congr ((ae_restrict_mem measurableSet_Icc).mono fun r hr => by
      have hc := HasFDerivAt.comp (g := fun q : ℝ × X => graphFluct p hL gp n q.1 q.2)
        (f := fun v' : X => (avg (u r), v')) (v r)
        ((contDiffAt_graphFluct_five hL gp n (avg (u r)) (hv_R r (hsub_I hr))).differentiableAt (by norm_num)).hasFDerivAt
        ((hasFDerivAt_const (avg (u r)) (v r)).prodMk (hasFDerivAt_id (v r)))
      have hcomp_eq : ((fun q : ℝ × X => graphFluct p hL gp n q.1 q.2) ∘ fun v' : X => (avg (u r), v')) =
          fun v' : X => graphFluct p hL gp n (avg (u r)) v' := rfl
      rw [hcomp_eq] at hc
      have happ := congrArg (fun L : X →L[ℝ] X => e • L (V_fn r)) hc.fderiv
      simpa only [F_app, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.id_apply] using happ.symm)
  exact ((((h1.sub h2).aestronglyMeasurable measurableSet_Icc).sub h3).indicator measurableSet_Ioo).congr
    (Eventually.of_forall fun r => by
      dsimp only [Set.indicator]
      by_cases hr : r ∈ Ioo t₀ T
      · rw [ite_eq_left hr, ite_eq_left hr]; rfl
      · rw [ite_eq_right hr, ite_eq_right hr])

/-- Equation (4.6)–(4.8): Unconditional transverse bound `‖u t - g.U (avg (u t)) (v t)‖ ≤ K_y * e`
on `[t₀, T]` (`t₀ ≥ 2`, `e * t₀ ≥ b / 4`), using `VelSmooth.norm_V_slow_of_coupled` + `graphFluct_lipschitz_v`. -/
theorem y_transverse_bound {p : Model} (ip : IncomingParams p)
    {b : ℝ} (hb : 0 < b)
    {r_G2 e_G2 C_V : ℝ}
    (_hr_G2 : 0 < r_G2) (hr_G2_le : r_G2 ≤ ip.R_inc)
    (_he_G2 : 0 < e_G2) (he_G2_le : e_G2 ≤ ip.e_safe)
    (hC_V : 0 < C_V)
    (hVslow_bd : ∀ (n : ℕ) {e T t : ℝ} {u₀ v₀ : X} {u v : ℝ → X} {V_slow : X},
      e ∈ Ioo 0 e_G2 → t ∈ Ioc 0 T → 2 ≤ t → e * t ≤ 2 * ip.rp.b_max →
      mild p n 1 0 (Icc 0 T) u₀ (fun r => F p n e (u r) (v r)) u →
      mild p n e 0 (Icc 0 T) v₀ (fun r => e • G p n e (u r) (v r)) v →
      (∀ r ∈ Icc 0 T, ‖u r‖ < r_G2 ∧ ‖v r‖ < r_G2) →
      proj n V_slow = V_slow → lap p (v t) (V_slow - G p n e (u t) (v t)) →
      ‖V_slow‖ ≤ C_V * (1 + (e * t)⁻¹))
    {n : ℕ} {e t₀ T C_0 : ℝ} {u₀ v₀ : X} {u v : ℝ → X}
    (he : e ∈ Ioo 0 e_G2) (ht₀_2 : 2 ≤ t₀) (ht₀_b : b / 4 ≤ e * t₀)
    (ht₀T : t₀ ≤ T) (hTe : e * T ≤ 2 * ip.rp.b_max) (hC_0 : 0 ≤ C_0)
    (hmu : mild p n 1 0 (Icc 0 T) u₀ (fun r => F p n e (u r) (v r)) u)
    (hmv : mild p n e 0 (Icc 0 T) v₀ (fun r => e • G p n e (u r) (v r)) v)
    (hbd : ∀ r ∈ Icc 0 T, ‖u r‖ < r_G2 ∧ ‖v r‖ < r_G2)
    (ha_bd : ∀ r ∈ Icc t₀ T, |avg (u r)| < ip.rp.fc.fb.gp.A_g)
    (hU_lt : ∀ r ∈ Icc t₀ T, ‖(buildChart ip.rp.fc n).U (avg (u r)) (v r)‖ < ip.R_inc)
    (hy0 : ‖u t₀ - (buildChart ip.rp.fc n).U (avg (u t₀)) (v t₀)‖ ≤ C_0 * e) :
    let g := buildChart ip.rp.fc n
    let C_y := (5 / 4 : ℝ) * ip.C_Fe + ip.rp.fc.fb.gp.C_v * C_V * (1 + 4 / b)
    let K_y := max C_0 (2 * C_y / μ p 1)
    ∀ t ∈ Icc t₀ T, ‖u t - g.U (avg (u t)) (v t)‖ ≤ K_y * e := by
  intro g C_y K_y
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have he_safe : e ∈ Icc 0 ip.e_safe := ⟨he.1.le, he.2.le.trans he_G2_le⟩
  have hLF : 0 < ip.L_F_e := lt_of_lt_of_le one_pos ip.hL_F_e_ge
  let gp := ip.rp.fc.fb.gp
  let y : ℝ → X := fun r => u r - g.U (avg (u r)) (v r)
  have hv_Vg : ∀ r ∈ Icc 0 T, ‖v r‖ < gp.V_g := fun r hr => by
    linarith [(hbd r hr).2.trans_le hr_G2_le, ip.hR_inc_le_V, ip.rp.hV_red_le_Vc, ip.rp.fc.hV_eq, ip.rp.fc.fb.hV₀_pos, ip.rp.fc.fb.hV₀_le]
  have hv_R : ∀ r ∈ Icc 0 T, ‖v r‖ < gp.R_g := fun r hr => lt_of_lt_of_le (hv_Vg r hr) gp.hV_le_R
  have hy_avg : ∀ r ∈ Icc t₀ T, avg (y r) = 0 := fun r hr => by
    have : y r = Q (u r) - graphFluct p hL gp n (avg (u r)) (v r) := by
      change u r - (flat (avg (u r)) + _) = (u r - flat (avg (u r))) - _; abel
    rw [this]; change avgCLM (Q (u r) - _) = 0; rw [map_sub]
    change avg (Q (u r)) - avg (graphFluct p hL gp n (avg (u r)) (v r)) = 0
    rw [show avg (Q (u r)) = 0 by simp [Q, avg, flat_apply],
      avg_graphFluct hL gp n (avg (u r)) (hv_R r ⟨by linarith [hr.1, ht₀_2], hr.2⟩), sub_self]
  have hsub_I : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left (by linarith [ht₀_2])
  have hU_c : ContinuousOn (fun r => g.U (avg (u r)) (v r)) (Icc t₀ T) := fun r hr =>
    ContinuousAt.comp_continuousWithinAt
      (g := fun q : ℝ × X => g.U q.1 q.2) (f := fun s : ℝ => (avg (u s), v s))
      ((contDiffAt_graphU_five hL gp n (avg (u r)) (hv_R r (hsub_I hr))).continuousAt)
      ((avgCLM.continuous.comp_continuousOn (hmu.2.1.mono hsub_I) r hr).prodMk ((hmv.2.1.mono hsub_I) r hr))
  have hy_c : ContinuousOn y (Icc t₀ T) := (hmu.2.1.mono hsub_I).sub hU_c
  have hF_c := contOn_of_lip2 hLF hmu.2.1 hmv.2.1 fun r hr s hs =>
    ip.hF_lip n e he_safe _ _ _ _ ((hbd r hr).1.trans_le hr_G2_le) ((hbd r hr).2.trans_le hr_G2_le)
      ((hbd s hs).1.trans_le hr_G2_le) ((hbd s hs).2.trans_le hr_G2_le)
  have hF0_c := contOn_of_lip2 hLF hU_c (hmv.2.1.mono hsub_I) fun r hr s hs =>
    ip.hF_lip n 0 ⟨le_rfl, ip.he_safe_pos.le⟩ _ _ _ _ (hU_lt r hr) ((hbd r (hsub_I hr)).2.trans_le hr_G2_le)
      (hU_lt s hs) ((hbd s (hsub_I hs)).2.trans_le hr_G2_le)
  let V_fn : ℝ → X := fun r => e⁻¹ • deriv v r
  let f_y : ℝ → X := fun r =>
    Q (F p n e (u r) (v r) - F p n 0 (g.U (avg (u r)) (v r)) (v r)) -
      avg (F p n e (u r) (v r) - F p n 0 (g.U (avg (u r)) (v r)) (v r)) •
        deriv (fun a => graphFluct p hL gp n a (v r)) (avg (u r)) -
      e • fderiv ℝ (fun v' => graphFluct p hL gp n (avg (u r)) v') (v r) (V_fn r)
  let f_yc : ℝ → X := fun r => if r ∈ Ioo t₀ T then f_y r else 0
  have hV_spec : ∀ r ∈ Ioo t₀ T, ‖V_fn r‖ ≤ C_V * (1 + 4 / b) ∧ HasDerivAt v (e • V_fn r) r := fun r hr => by
    have hr0 : r ∈ Ioo 0 T := ⟨by linarith [hr.1, ht₀_2], hr.2⟩
    obtain ⟨V_s, hVp, hlap_v, _, _, hv_d⟩ := coupled_v_strong_deriv ip n he.1 he_safe.2 ⟨hr0.1, hr0.2.le⟩
      hmu hmv (fun s hs => (hbd s hs).1.trans_le hr_G2_le) (fun s hs => (hbd s hs).2.trans_le hr_G2_le)
    have hV_eq : V_fn r = V_s := by dsimp only [V_fn]; rw [(hv_d hr0.2).deriv, smul_smul, inv_mul_cancel₀ he.1.ne', one_smul]
    rw [hV_eq]; refine ⟨?_, hv_d hr0.2⟩
    refine (hVslow_bd n he ⟨hr0.1, hr0.2.le⟩ (by linarith [hr.1, ht₀_2])
      ((mul_le_mul_of_nonneg_left hr.2.le he.1.le).trans hTe) hmu hmv hbd hVp hlap_v).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC_V.le)
    calc (e * r)⁻¹ ≤ (b / 4)⁻¹ := inv_anti₀ (by linarith) (ht₀_b.trans (mul_le_mul_of_nonneg_left hr.1.le he.1.le))
      _ = 4 / b := by field_simp [hb.ne']
  have hV_meas := y_V_meas ht₀_2 he.1 hmv.2.1 (fun r hr => (hV_spec r hr).2)
  have hCy_nn : 0 ≤ C_y := by have := ip.hC_Fe_pos; have := gp.hC_v_pos; dsimp only [C_y]; positivity
  have hfy_bd : ∀ r ∈ Ioo t₀ T, ‖f_y r‖ ≤ (μ p 1 / 2) * ‖y r‖ + C_y * e := fun r hr =>
    y_forcing_bound ip n he.1 he_safe
      ((hbd r ⟨by linarith [hr.1, ht₀_2], hr.2.le⟩).1.trans_le hr_G2_le)
      ((hbd r ⟨by linarith [hr.1, ht₀_2], hr.2.le⟩).2.trans_le hr_G2_le)
      (hU_lt r ⟨hr.1.le, hr.2.le⟩) (hv_R r ⟨by linarith [hr.1, ht₀_2], hr.2.le⟩) (hV_spec r hr).1
  obtain ⟨hd_y, hQ_fy⟩ := y_forcing_deriv_and_Q ip n hmu hF_c ht₀_2 ha_bd hv_R hv_Vg (fun r hr => (hV_spec r hr).2)
  have hf_yc_meas : AEStronglyMeasurable f_yc (volume.restrict (Icc t₀ T)) :=
    y_forcing_meas ip n hsub_I (hmu.2.1.mono hsub_I) (hmv.2.1.mono hsub_I) ((hF_c.mono hsub_I).sub hF0_c) hv_R hV_meas
  obtain ⟨M_y, _, hM_y⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_isMaxOn (nonempty_Icc.mpr ht₀T) hy_c.norm
  have hf_yc_bd : ∀ r ∈ Icc t₀ T, ‖f_yc r‖ ≤ (μ p 1 / 2) * ‖y M_y‖ + C_y * e := fun r hr => by
    by_cases hro : r ∈ Ioo t₀ T
    · simp only [f_yc, ite_eq_left hro]
      exact (hfy_bd r hro).trans (add_le_add (mul_le_mul_of_nonneg_left (hM_y hr) (by positivity)) le_rfl)
    · simp only [f_yc, ite_eq_right hro, norm_zero]
      exact add_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (mul_nonneg hCy_nn he.1.le)
  exact y_gronwall_finish ht₀T he.1 hC_0 hCy_nn hμ1 hy_c hf_yc_meas hf_yc_bd hy0
    (fun r hr => by have ha0 : avg (y r) = 0 := hy_avg r hr; change Q (y r) = y r; simp only [Q, ha0, flat_zero, sub_zero])
    (fun r hr => by dsimp only [f_yc]; rw [ite_eq_left hr]; exact hQ_fy r hr)
    (fun r hr => by dsimp only [f_yc]; rw [ite_eq_left hr]; exact hfy_bd r hr)
    (duhamel_of_hasDerivAt_lap_bounded hy_c hf_yc_meas hf_yc_bd
      (fun r hr j => by dsimp only [f_yc]; rw [ite_eq_left hr]; exact hd_y r hr j))

/-! ### 3. Continuity of `duNeg1` and unconditional bootstrap for (4.2) -/

lemma graphFv_eq_fderiv_F {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a : ℝ} {v : X} (hs : safe p 0 (graphU p hL gp n a v) v) :
    graphFv p hL gp n a v =
      fderiv ℝ (fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2) (0, graphU p hL gp n a v, v) (0, 0, flat 1) := by
  have hF_d := ((contDiffAt_F hL 0 hs).differentiableAt (by simp)).hasFDerivAt
  have hin : HasFDerivAt (fun v' : X => ((0 : ℝ), graphU p hL gp n a v, v'))
      ((0 : X →L[ℝ] ℝ).prod ((0 : X →L[ℝ] X).prod (ContinuousLinearMap.id ℝ X))) v :=
    (hasFDerivAt_const (0 : ℝ) v).prodMk ((hasFDerivAt_const _ v).prodMk (hasFDerivAt_id v))
  have hc := hF_d.comp (g := fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2)
    (f := fun v' : X => ((0 : ℝ), graphU p hL gp n a v, v')) v hin
  have hcomp_eq : ((fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2) ∘ fun v' : X => ((0 : ℝ), graphU p hL gp n a v, v')) =
      fun v' : X => F p 0 0 (graphU p hL gp n a v) v' := rfl
  rw [hcomp_eq] at hc
  have h1 : fderiv ℝ (fun v' => F p 0 0 (graphU p hL gp n a v) v') v (flat 1) =
      fderiv ℝ (fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2) (0, graphU p hL gp n a v, v) (0, 0, flat 1) := by
    have hf := congrArg (fun L : X →L[ℝ] X => L (flat 1)) hc.fderiv
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply] using hf
  rw [← h1, fderiv_F_v_eq_mulX hL 0 hs, mulX_comm, mulX_flat p hL, one_smul]
  ext j; simp [proj_apply, graphFv]

lemma norm_graphFv_le_ip {p : Model} (ip : IncomingParams p) (n : ℕ)
    {a : ℝ} {v : X} (hu : ‖graphU p ip.rp.fc.fb.hL ip.rp.fc.fb.gp n a v‖ < ip.R_inc)
    (hv : ‖v‖ < ip.R_inc) :
    ‖graphFv p ip.rp.fc.fb.hL ip.rp.fc.fb.gp n a v‖ ≤ ip.L_F_e := by
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  have h0e : (0 : ℝ) ∈ Icc 0 ip.e_safe := ⟨le_rfl, ip.he_safe_pos.le⟩
  have hs : safe p 0 (graphU p hL ip.rp.fc.fb.gp n a v) v := ip.hsafe_ball 0 h0e _ _ hu hv
  have hfv_eq : graphFv p hL ip.rp.fc.fb.gp n a v =
      fderiv ℝ (fun v' => F p 0 0 (graphU p hL ip.rp.fc.fb.gp n a v) v') v (flat 1) := by
    rw [fderiv_F_v_eq_mulX hL 0 hs, mulX_comm, mulX_flat p hL, one_smul]
    ext j; simp [proj_apply, graphFv]
  have hd : DifferentiableAt ℝ (fun v' => F p 0 0 (graphU p hL ip.rp.fc.fb.gp n a v) v') v :=
    ((contDiffAt_F hL 0 hs).differentiableAt (by simp)).comp
      (g := fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2)
      (f := fun v' : X => ((0 : ℝ), graphU p hL ip.rp.fc.fb.gp n a v, v')) v
      ((differentiableAt_const (0 : ℝ)).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))
  have hev_lip : ∀ᶠ v' in 𝓝 v,
      ‖F p 0 0 (graphU p hL ip.rp.fc.fb.gp n a v) v' - F p 0 0 (graphU p hL ip.rp.fc.fb.gp n a v) v‖ ≤
        ip.L_F_e * ‖v' - v‖ := by
    filter_upwards [(continuous_norm.continuousAt (x := v)).eventually (gt_mem_nhds hv)] with v' hv'
    have h := ip.hF_lip 0 0 h0e _ v' _ v hu hv' hu hv
    simpa only [sub_self, norm_zero, max_eq_right (norm_nonneg _)] using h
  have hlip : ‖fderiv ℝ (fun v' => F p 0 0 (graphU p hL ip.rp.fc.fb.gp n a v) v') v‖ ≤ ip.L_F_e :=
    norm_fderiv_le_of_local_lip (by linarith [ip.hL_F_e_ge]) hd hev_lip
  rw [hfv_eq]
  exact ((fderiv ℝ _ _).le_opNorm (flat 1)).trans
    (by rw [FoldExit.Spectral.norm_flat, abs_one, mul_one]; exact hlip)

lemma continuousOn_duNeg1_src {p : Model} (ip : IncomingParams p) (n : ℕ)
    {T : ℝ} {v ξ : ℝ → X}
    (hv_c : ContinuousOn v (Icc 0 T)) (hξ_c : ContinuousOn ξ (Icc 0 T))
    (hon_v : ∀ t ∈ Icc 0 T, onLower p n (buildChart ip.rp.fc n) (v t) ∧
      0 < (buildChart ip.rp.fc n).height (v t))
    (hU_lt : ∀ t ∈ Icc 0 T, ‖(buildChart ip.rp.fc n).lower (v t)‖ < ip.R_inc)
    (hv_lt : ∀ t ∈ Icc 0 T, ‖v t‖ < ip.R_inc) :
    ContinuousOn (fun t => duNeg1 ip.rp.fc n (v t) (ξ t)) (Icc 0 T) := by
  let fc := ip.rp.fc; let hL := fc.fb.hL; let gp := fc.fb.gp; let g := buildChart fc n
  have hdu_c : ContinuousOn (fun t => duNeg1 fc n (v t)) (Icc 0 T) := by
    have hv_R : ∀ t ∈ Icc 0 T, ‖v t‖ < gp.R_g := fun t ht => by
      linarith [hv_lt t ht, ip.hR_inc_le_V, ip.rp.hV_red_le_Vc, fc.hV_eq, fc.fb.hV₀_pos, fc.fb.hV₀_le, gp.hV_le_R]
    have hlow_c : ContinuousOn (fun t => g.low (v t)) (Icc 0 T) := fun t ht =>
      ((hon_v t ht).1.2.2.2.2.2.2 (hon_v t ht).2).2.1.continuousAt.comp_continuousWithinAt (hv_c t ht)
    have hpair_c : ContinuousOn (fun t => (g.low (v t), v t)) (Icc 0 T) := hlow_c.prodMk hv_c
    have hU_c : ContinuousOn (fun t => g.lower (v t)) (Icc 0 T) := fun t ht =>
      ContinuousAt.comp_continuousWithinAt
        (g := fun q : ℝ × X => g.U q.1 q.2) (f := fun s : ℝ => (g.low (v s), v s))
        (contDiffAt_graphU_five hL gp n (g.low (v t)) (hv_R t ht)).continuousAt (hpair_c t ht)
    have hUa_c : ContinuousOn (fun t => deriv (fun b => g.U b (v t)) (g.low (v t))) (Icc 0 T) := fun t ht => by
      have hfd_p : ContinuousAt (fun q : ℝ × X => fderiv ℝ (fun z : ℝ × X => g.U z.1 z.2) q (1, 0)) (g.low (v t), v t) :=
        ((contDiffAt_graphU_five hL gp n (g.low (v t)) (hv_R t ht)).fderiv_right
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 5)).continuousAt.clm_apply continuousAt_const
      have heq_s : ∀ s ∈ Icc 0 T,
          deriv (fun b => g.U b (v s)) (g.low (v s)) =
            fderiv ℝ (fun q : ℝ × X => g.U q.1 q.2) (g.low (v s), v s) (1, 0) := fun s hs =>
        (HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × X => graphU p hL gp n q.1 q.2) (g.low (v s))
          ((contDiffAt_graphU_five hL gp n (g.low (v s)) (hv_R s hs)).differentiableAt (by norm_num)).hasFDerivAt
          ((hasDerivAt_id (g.low (v s))).prodMk (hasDerivAt_const (g.low (v s)) (v s)))).deriv
      exact (ContinuousAt.comp_continuousWithinAt
        (g := fun q : ℝ × X => fderiv ℝ (fun z : ℝ × X => g.U z.1 z.2) q (1, 0))
        (f := fun s : ℝ => (g.low (v s), v s)) hfd_p (hpair_c t ht)).congr heq_s (heq_s t ht)
    have ha0_v : ∀ t ∈ Icc 0 T, |g.low (v t)| < fc.fb.A₀ := fun t ht => by
      have h1 : |g.low (v t)| < fc.A_c := (hon_v t ht).1.2.1
      linarith [h1, fc.hA_eq, fc.fb.hA₀_pos]
    have hv0_v : ∀ t ∈ Icc 0 T, ‖v t‖ < fc.fb.V₀ := fun t ht => by
      have h1 : ‖v t‖ < fc.V_c := (hon_v t ht).1.1.2.1
      linarith [h1, fc.hV_eq, fc.fb.hV₀_pos]
    have hAa_c : ContinuousOn (fun t => deriv (fun b => speed p n g b (v t)) (g.low (v t))) (Icc 0 T) := fun t ht => by
      have hfd_p : ContinuousAt (fun q : ℝ × X => fderiv ℝ (fun z : ℝ × X => speed p n g z.1 z.2) q (1, 0)) (g.low (v t), v t) :=
        ((contDiffAt_speed_five_chart fc n (ha0_v t ht) (hv0_v t ht)).fderiv_right
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 5)).continuousAt.clm_apply continuousAt_const
      have heq_s : ∀ s ∈ Icc 0 T,
          deriv (fun b => speed p n g b (v s)) (g.low (v s)) =
            fderiv ℝ (fun q : ℝ × X => speed p n g q.1 q.2) (g.low (v s), v s) (1, 0) := fun s hs =>
        (HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × X => speed p n g q.1 q.2) (g.low (v s))
          ((contDiffAt_speed_five_chart fc n (ha0_v s hs) (hv0_v s hs)).differentiableAt (by norm_num)).hasFDerivAt
          ((hasDerivAt_id (g.low (v s))).prodMk (hasDerivAt_const (g.low (v s)) (v s)))).deriv
      exact (ContinuousAt.comp_continuousWithinAt
        (g := fun q : ℝ × X => fderiv ℝ (fun z : ℝ × X => speed p n g z.1 z.2) q (1, 0))
        (f := fun s : ℝ => (g.low (v s), v s)) hfd_p (hpair_c t ht)).congr heq_s (heq_s t ht)
    have hFu_c : ContinuousOn (fun t => fderiv ℝ (fun u' => F p n 0 u' (v t)) (g.lower (v t))) (Icc 0 T) := fun t ht => by
      have hs0 : safe p 0 (g.lower (v t)) (v t) := ip.hsafe_ball 0 ⟨le_rfl, ip.he_safe_pos.le⟩ _ _ (hU_lt t ht) (hv_lt t ht)
      let emb : X →L[ℝ] (ℝ × X × X) := (0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] X))
      have hfd := ((contDiffAt_F hL n hs0).fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
      have hc := ((ContinuousLinearMap.compL ℝ X (ℝ × X × X) X).flip emb).continuous.continuousAt.comp hfd
      have harg_c : ContinuousWithinAt (fun s : ℝ => ((0 : ℝ), g.lower (v s), v s)) (Icc 0 T) t :=
        continuousWithinAt_const.prodMk ((hU_c t ht).prodMk (hv_c t ht))
      have heq_s : ∀ s ∈ Icc 0 T,
          fderiv ℝ (fun u' => F p n 0 u' (v s)) (g.lower (v s)) =
            (fderiv ℝ (fun z : ℝ × X × X => F p n z.1 z.2.1 z.2.2) (0, g.lower (v s), v s)).comp emb := fun s hs => by
        have hs' := ip.hsafe_ball 0 ⟨le_rfl, ip.he_safe_pos.le⟩ _ _ (hU_lt s hs) (hv_lt s hs)
        exact (((contDiffAt_F hL n hs').differentiableAt (by simp)).hasFDerivAt.comp
          (g := fun z : ℝ × X × X => F p n z.1 z.2.1 z.2.2)
          (f := fun u' : X => ((0 : ℝ), u', v s)) (g.lower (v s))
          ((hasFDerivAt_const (0 : ℝ) _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)))).fderiv
      exact (ContinuousAt.comp_continuousWithinAt
        (g := fun z : ℝ × X × X => (fderiv ℝ (fun w : ℝ × X × X => F p n w.1 w.2.1 w.2.2) z).comp emb)
        (f := fun s : ℝ => ((0 : ℝ), g.lower (v s), v s)) hc harg_c).congr heq_s (heq_s t ht)
    have hfv_c : ContinuousOn (fun t => graphFv p hL gp n (g.low (v t)) (v t)) (Icc 0 T) := fun t ht => by
      have hs0 : safe p 0 (g.lower (v t)) (v t) := ip.hsafe_ball 0 ⟨le_rfl, ip.he_safe_pos.le⟩ _ _ (hU_lt t ht) (hv_lt t ht)
      have hfd_p : ContinuousAt (fun z : ℝ × X × X => fderiv ℝ (fun w : ℝ × X × X => F p 0 w.1 w.2.1 w.2.2) z (0, 0, flat 1))
          (0, g.lower (v t), v t) :=
        ((contDiffAt_F hL 0 hs0).fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.clm_apply continuousAt_const
      have harg_c : ContinuousWithinAt (fun s : ℝ => ((0 : ℝ), g.lower (v s), v s)) (Icc 0 T) t :=
        continuousWithinAt_const.prodMk ((hU_c t ht).prodMk (hv_c t ht))
      have heq_s : ∀ s ∈ Icc 0 T,
          graphFv p hL gp n (g.low (v s)) (v s) =
            fderiv ℝ (fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2) (0, g.lower (v s), v s) (0, 0, flat 1) := fun s hs =>
        graphFv_eq_fderiv_F hL gp n (ip.hsafe_ball 0 ⟨le_rfl, ip.he_safe_pos.le⟩ _ _ (hU_lt s hs) (hv_lt s hs))
      exact (ContinuousAt.comp_continuousWithinAt
        (g := fun z : ℝ × X × X => fderiv ℝ (fun w : ℝ × X × X => F p 0 w.1 w.2.1 w.2.2) z (0, 0, flat 1))
        (f := fun s : ℝ => ((0 : ℝ), g.lower (v s), v s)) hfd_p harg_c).congr heq_s (heq_s t ht)
    intro t ht
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    let h_lo := g.height (v t) / 2
    have hh_lo : 0 < h_lo := half_pos (hon_v t ht).2
    let C_s : ℝ := 2 * (1 + (9 / 4) * (μ p 1)⁻¹)
    let C_m : ℝ := ‖mulXCLM p hL‖
    let c_A : ℝ := (5 / 12 : ℝ) * Real.sqrt (4 / 11)
    let M_fv : ℝ := ip.L_F_e
    have hM_fv : 0 ≤ M_fv := by linarith [ip.hL_F_e_ge]
    let K_A : ℝ := (5 / 4 : ℝ) * ((gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv) / (c_A ^ 2 * h_lo)
    let K_U : ℝ := (gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv / (c_A * Real.sqrt h_lo) +
      (5 / 4 / (c_A * Real.sqrt h_lo) * (gp.C₁ * gp.R_g) + 1) *
        (2 * (μ p 1)⁻¹ * (gp.C₁ * gp.R_g) * (C_s * C_m * M_fv) + 2 * (μ p 1)⁻¹ * C_m * M_fv)
    let K_Fu : ℝ := (5 / 4 / (c_A * Real.sqrt h_lo) * (gp.C₁ * gp.R_g) + 1) *
        (2 * (μ p 1)⁻¹ * (9 / 4) * (C_s * C_m * M_fv)) +
      (5 / 4 / (c_A * Real.sqrt h_lo)) * (C_s * C_m * M_fv)
    let K_fv : ℝ := (5 / 4 / (c_A * Real.sqrt h_lo) * (gp.C₁ * gp.R_g) + 1) *
        (2 * (1 + (9 / 4) * (μ p 1)⁻¹) * C_m) +
      (5 / 4 / (c_A * Real.sqrt h_lo)) * C_m
    let K_tot : ℝ := K_A + K_U + K_Fu + K_fv + 1
    have hK_pos : 0 < K_tot := by
      have hμ1 := mu_pos hL one_pos; have := gp.hC₁_pos; have := gp.hR_pos; have := norm_nonneg (mulXCLM p hL)
      have hcs : 0 < C_s := by positivity
      have hca : 0 < c_A := by positivity
      positivity
    have hht_c : ContinuousOn (fun s => g.height (v s)) (Icc 0 T) := fun s hs =>
      (avgCLM.continuous.continuousAt.sub
        ((hgt_min_contDiffAt fc n (hon_v s hs).1.1.2.2).continuousAt.comp
          (g := fun z : X => g.hgt (g.fold z) z) (f := Q) (by
            have hQ : ContinuousAt Q (v s) := by
              exact QCLM.continuous.continuousAt.congr (Eventually.of_forall fun z => QCLM_eq_Q z)
            exact hQ))).comp_continuousWithinAt (hv_c s hs)
    have hη := div_pos hε hK_pos
    obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousWithinAt_iff.mp (hht_c t ht) h_lo hh_lo
    obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousWithinAt_iff.mp (hAa_c t ht) (ε / K_tot) hη
    obtain ⟨δ3, hδ3, h3⟩ := Metric.continuousWithinAt_iff.mp (hUa_c t ht) (ε / K_tot) hη
    obtain ⟨δ4, hδ4, h4⟩ := Metric.continuousWithinAt_iff.mp (hFu_c t ht) (ε / K_tot) hη
    obtain ⟨δ5, hδ5, h5⟩ := Metric.continuousWithinAt_iff.mp (hfv_c t ht) (ε / K_tot) hη
    refine ⟨min δ1 (min δ2 (min δ3 (min δ4 δ5))), lt_min hδ1 (lt_min hδ2 (lt_min hδ3 (lt_min hδ4 hδ5))), fun s hs hds => ?_⟩
    have hh_s : h_lo ≤ g.height (v s) := by
      have hd_h := h1 hs (lt_of_lt_of_le hds (min_le_left _ _))
      rw [Real.dist_eq] at hd_h; dsimp only [h_lo] at hd_h ⊢; linarith [(abs_lt.mp hd_h).1]
    have hmin_h : h_lo ≤ min (g.height (v s)) (g.height (v t)) := le_min hh_s (by dsimp only [h_lo]; linarith [(hon_v t ht).2])
    have haux := duNeg1_lip_aux fc n (hon_v s hs).1 (hon_v t ht).1 (hon_v s hs).2 (hon_v t ht).2 hM_fv
      (norm_graphFv_le_ip ip n (hU_lt s hs) (hv_lt s hs)) (norm_graphFv_le_ip ip n (hU_lt t ht) (hv_lt t ht))
    have dA : |deriv (fun b => speed p n g b (v s)) (g.low (v s)) - deriv (fun b => speed p n g b (v t)) (g.low (v t))| < ε / K_tot := by
      simpa [Real.dist_eq] using h2 hs (lt_of_lt_of_le hds ((min_le_right _ _).trans (min_le_left _ _)))
    have dU : ‖deriv (fun b => g.U b (v s)) (g.low (v s)) - deriv (fun b => g.U b (v t)) (g.low (v t))‖ < ε / K_tot := by
      simpa [dist_eq_norm] using h3 hs (lt_of_lt_of_le hds ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have dFu : ‖fderiv ℝ (fun u' => F p n 0 u' (v s)) (g.lower (v s)) - fderiv ℝ (fun u' => F p n 0 u' (v t)) (g.lower (v t))‖ < ε / K_tot := by
      simpa [dist_eq_norm] using h4 hs (lt_of_lt_of_le hds ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have dfv : ‖graphFv p hL gp n (g.low (v s)) (v s) - graphFv p hL gp n (g.low (v t)) (v t)‖ < ε / K_tot := by
      simpa [dist_eq_norm] using h5 hs (lt_of_lt_of_le hds ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    rw [dist_eq_norm]
    have hsq_le : Real.sqrt h_lo ≤ Real.sqrt (min (g.height (v s)) (g.height (v t))) := Real.sqrt_le_sqrt hmin_h
    have hK_nn : 0 ≤ K_A ∧ 0 ≤ K_U ∧ 0 ≤ K_Fu ∧ 0 ≤ K_fv := by
      have hμ1 := mu_pos hL one_pos; have := gp.hC₁_pos; have := gp.hR_pos; have := norm_nonneg (mulXCLM p hL)
      refine ⟨by positivity, by positivity, by positivity, by positivity⟩
    have hbound : ‖duNeg1 fc n (v s) - duNeg1 fc n (v t)‖ ≤
        K_A * |deriv (fun b => speed p n g b (v s)) (g.low (v s)) - deriv (fun b => speed p n g b (v t)) (g.low (v t))| +
        K_U * ‖deriv (fun b => g.U b (v s)) (g.low (v s)) - deriv (fun b => g.U b (v t)) (g.low (v t))‖ +
        K_Fu * ‖fderiv ℝ (fun u' => F p n 0 u' (v s)) (g.lower (v s)) - fderiv ℝ (fun u' => F p n 0 u' (v t)) (g.lower (v t))‖ +
        K_fv * ‖graphFv p hL gp n (g.low (v s)) (v s) - graphFv p hL gp n (g.low (v t)) (v t)‖ := by
      refine haux.trans ?_
      have hdiv1 : ∀ a ≥ (0 : ℝ), a / (c_A ^ 2 * min (g.height (v s)) (g.height (v t))) ≤ a / (c_A ^ 2 * h_lo) :=
        fun a ha => div_le_div_of_nonneg_left ha (by positivity) (mul_le_mul_of_nonneg_left hmin_h (by positivity))
      have hdiv2 : ∀ a ≥ (0 : ℝ), a / (c_A * Real.sqrt (min (g.height (v s)) (g.height (v t)))) ≤ a / (c_A * Real.sqrt h_lo) :=
        fun a ha => div_le_div_of_nonneg_left ha (by positivity) (mul_le_mul_of_nonneg_left hsq_le (by positivity))
      have hcoef1 := hdiv1 ((5 / 4 : ℝ) * ((gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv))
        (by have := gp.hC₁_pos; have := gp.hR_pos; have := norm_nonneg (mulXCLM p hL); have := mu_pos hL one_pos; positivity)
      have hcoef2 := hdiv2 ((gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv)
        (by have := gp.hC₁_pos; have := gp.hR_pos; have := norm_nonneg (mulXCLM p hL); have := mu_pos hL one_pos; positivity)
      have hcoef3 : (5 / 4 : ℝ) / (c_A * Real.sqrt (min (g.height (v s)) (g.height (v t)))) ≤
          (5 / 4 : ℝ) / (c_A * Real.sqrt h_lo) := hdiv2 (5 / 4) (by norm_num)
      have hA_le := mul_le_mul_of_nonneg_right hcoef1
        (abs_nonneg (deriv (fun b => speed p n g b (v s)) (g.low (v s)) - deriv (fun b => speed p n g b (v t)) (g.low (v t))))
      have hU_le := mul_le_mul_of_nonneg_right hcoef2
        (norm_nonneg (deriv (fun b => g.U b (v s)) (g.low (v s)) - deriv (fun b => g.U b (v t)) (g.low (v t))))
      have hC3_nn : 0 ≤ 5 / 4 / (c_A * Real.sqrt h_lo) := by positivity
      have hlin : (5 / 4 / (c_A * Real.sqrt (min (g.height (v s)) (g.height (v t)))) * (gp.C₁ * gp.R_g) + 1) ≤
          5 / 4 / (c_A * Real.sqrt h_lo) * (gp.C₁ * gp.R_g) + 1 :=
        add_le_add (mul_le_mul_of_nonneg_right hcoef3 (mul_nonneg gp.hC₁_pos.le gp.hR_pos.le)) le_rfl
      have hinner_nn : 0 ≤ 2 * (μ p 1)⁻¹ * ((9 / 4) * ‖fderiv ℝ (fun u' => F p n 0 u' (v s)) (g.lower (v s)) - fderiv ℝ (fun u' => F p n 0 u' (v t)) (g.lower (v t))‖ +
            (gp.C₁ * gp.R_g) * ‖deriv (fun b => g.U b (v s)) (g.low (v s)) - deriv (fun b => g.U b (v t)) (g.low (v t))‖) * (C_s * C_m * M_fv) +
          2 * (1 + (9 / 4) * (μ p 1)⁻¹) * C_m * ‖graphFv p hL gp n (g.low (v s)) (v s) - graphFv p hL gp n (g.low (v t)) (v t)‖ +
          2 * (μ p 1)⁻¹ * C_m * M_fv * ‖deriv (fun b => g.U b (v s)) (g.low (v s)) - deriv (fun b => g.U b (v t)) (g.low (v t))‖ := by
        have := mu_pos hL one_pos; have := gp.hC₁_pos; have := gp.hR_pos; have := norm_nonneg (mulXCLM p hL); positivity
      have hterm3 := mul_le_mul_of_nonneg_right hlin hinner_nn
      have hterm4 := mul_le_mul_of_nonneg_right hcoef3
        (by have := mu_pos hL one_pos; have := norm_nonneg (mulXCLM p hL); positivity :
          0 ≤ ‖fderiv ℝ (fun u' => F p n 0 u' (v s)) (g.lower (v s)) - fderiv ℝ (fun u' => F p n 0 u' (v t)) (g.lower (v t))‖ * (C_s * C_m * M_fv) +
            C_m * ‖graphFv p hL gp n (g.low (v s)) (v s) - graphFv p hL gp n (g.low (v t)) (v t)‖)
      have hsum :
          5 / 4 * ((gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv) / (c_A ^ 2 * h_lo) *
              |deriv (fun b => speed p n g b (v s)) (g.low (v s)) - deriv (fun b => speed p n g b (v t)) (g.low (v t))| +
          (gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv / (c_A * Real.sqrt h_lo) *
              ‖deriv (fun b => g.U b (v s)) (g.low (v s)) - deriv (fun b => g.U b (v t)) (g.low (v t))‖ +
          (5 / 4 / (c_A * Real.sqrt h_lo) * (gp.C₁ * gp.R_g) + 1) *
            (2 * (μ p 1)⁻¹ * ((9 / 4) * ‖fderiv ℝ (fun u' => F p n 0 u' (v s)) (g.lower (v s)) - fderiv ℝ (fun u' => F p n 0 u' (v t)) (g.lower (v t))‖ +
                  (gp.C₁ * gp.R_g) * ‖deriv (fun b => g.U b (v s)) (g.low (v s)) - deriv (fun b => g.U b (v t)) (g.low (v t))‖) * (C_s * C_m * M_fv) +
                2 * (1 + (9 / 4) * (μ p 1)⁻¹) * C_m * ‖graphFv p hL gp n (g.low (v s)) (v s) - graphFv p hL gp n (g.low (v t)) (v t)‖ +
              2 * (μ p 1)⁻¹ * C_m * M_fv * ‖deriv (fun b => g.U b (v s)) (g.low (v s)) - deriv (fun b => g.U b (v t)) (g.low (v t))‖) +
          5 / 4 / (c_A * Real.sqrt h_lo) *
            (‖fderiv ℝ (fun u' => F p n 0 u' (v s)) (g.lower (v s)) - fderiv ℝ (fun u' => F p n 0 u' (v t)) (g.lower (v t))‖ * (C_s * C_m * M_fv) +
              C_m * ‖graphFv p hL gp n (g.low (v s)) (v s) - graphFv p hL gp n (g.low (v t)) (v t)‖) =
          K_A * |deriv (fun b => speed p n g b (v s)) (g.low (v s)) - deriv (fun b => speed p n g b (v t)) (g.low (v t))| +
          K_U * ‖deriv (fun b => g.U b (v s)) (g.low (v s)) - deriv (fun b => g.U b (v t)) (g.low (v t))‖ +
          K_Fu * ‖fderiv ℝ (fun u' => F p n 0 u' (v s)) (g.lower (v s)) - fderiv ℝ (fun u' => F p n 0 u' (v t)) (g.lower (v t))‖ +
          K_fv * ‖graphFv p hL gp n (g.low (v s)) (v s) - graphFv p hL gp n (g.low (v t)) (v t)‖ := by
        dsimp only [K_A, K_U, K_Fu, K_fv]; ring
      rw [← hsum]; exact add_le_add (add_le_add (add_le_add hA_le hU_le) hterm3) hterm4
    calc ‖duNeg1 fc n (v s) - duNeg1 fc n (v t)‖
        ≤ (K_A + K_U + K_Fu + K_fv) * (ε / K_tot) := by
          have := mul_le_mul_of_nonneg_left dA.le hK_nn.1
          have := mul_le_mul_of_nonneg_left dU.le hK_nn.2.1
          have := mul_le_mul_of_nonneg_left dFu.le hK_nn.2.2.1
          have := mul_le_mul_of_nonneg_left dfv.le hK_nn.2.2.2
          linarith only [hbound, ‹_ ≤ K_A * (ε / K_tot)›, ‹_ ≤ K_U * (ε / K_tot)›, ‹_ ≤ K_Fu * (ε / K_tot)›, ‹_ ≤ K_fv * (ε / K_tot)›]
      _ < K_tot * (ε / K_tot) := mul_lt_mul_of_pos_right (by linarith) hη
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  exact ContinuousOn.clm_apply hdu_c hξ_c

end FoldExit.Incoming
