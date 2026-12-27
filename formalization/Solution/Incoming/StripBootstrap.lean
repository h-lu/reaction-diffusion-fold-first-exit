module

public import Statement
public import Solution.Spectral.Scale
public import Solution.PDE.Mild
public import Solution.Geometry.Graph
public import Solution.Geometry.FoldChart
public import Solution.Geometry.Reduced
public import Solution.Incoming.Elliptic
public import Solution.Incoming.CoupledPDE
public import Solution.Incoming.TrackingUtil
public import Solution.Incoming.StripHelpers
public import Solution.Incoming.TrackingStrip

public section

/-! # Unconditional Strip Bootstrap for Section 4.1 (eq. 4.2)

Discharges all hypotheses of `TrackingStrip.strip_bounds` unconditionally on `[0, T]`
(`e * T ≤ b / 2`) for small `b > 0`, small initial fast offset `‖u₀ - g.lower v₀‖ ≤ c_r * √b`,
and small `e ∈ (0, e_strip)` via `F_diff_shift_bound`, `low_approx_neg_sqrt`,
`norm_duNeg1_le`, `continuousOn_duNeg1_src`, and a `sInf` continuity bootstrap.
-/

noncomputable section
open Filter Topology Set
open scoped Classical

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

private lemma norm_G_le_inc {p : Model} (ip : IncomingParams p) (n : ℕ)
    {e : ℝ} {u v : X} (he : e ∈ Icc 0 ip.e_safe) (hu : ‖u‖ < ip.R_inc) (hv : ‖v‖ < ip.R_inc) :
    ‖G p n e u v‖ ≤ ip.L_G_e * ip.R_inc + ip.C_Ge * ip.e_safe + 1 := by
  have h0e : (0 : ℝ) ∈ Icc 0 ip.e_safe := ⟨le_rfl, ip.he_safe_pos.le⟩
  have h0n : ‖(0 : X)‖ < ip.R_inc := by simpa using ip.hR_inc_pos
  have hG0 : G p n 0 0 0 = flat (-1) := by
    have hq : Q (G p n 0 0 0) = 0 := by
      simpa only [flat_zero] using Q_G_flat_eq_zero ip.rp.fc.fb.hL n 0 0
    have havg : avg (G p n 0 0 0) = -1 := by
      simp [G, avg, flat_apply, proj_apply, Q_apply]
    ext j
    have hqj : (G p n 0 0 0) j - flat (avg (G p n 0 0 0)) j = 0 := congrArg (fun w : X => w j) hq
    rw [havg] at hqj
    exact sub_eq_zero.mp hqj
  have h1 := ip.hG_e_lip n e he u v hu hv
  have h2 := ip.hG_lip n 0 h0e u v 0 0 hu hv h0n h0n
  rw [sub_zero, sub_zero] at h2
  have hmax : max ‖u‖ ‖v‖ ≤ ip.R_inc := max_le hu.le hv.le
  have hdecomp : G p n e u v =
      (G p n e u v - G p n 0 u v) + (G p n 0 u v - G p n 0 0 0) + G p n 0 0 0 := by abel
  calc ‖G p n e u v‖
      ≤ ‖G p n e u v - G p n 0 u v‖ + ‖G p n 0 u v - G p n 0 0 0‖ + ‖G p n 0 0 0‖ := by
        conv_lhs => rw [hdecomp]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ip.C_Ge * e + ip.L_G_e * ip.R_inc + 1 := by
        have hG0n : ‖G p n 0 0 0‖ = 1 := by rw [hG0, FoldExit.Spectral.norm_flat, abs_neg, abs_one]
        rw [hG0n]
        exact add_le_add (add_le_add h1
          (h2.trans (mul_le_mul_of_nonneg_left hmax (by linarith only [ip.hL_G_e_ge])))) le_rfl
    _ ≤ ip.L_G_e * ip.R_inc + ip.C_Ge * ip.e_safe + 1 := by
        linarith only [mul_le_mul_of_nonneg_left he.2 ip.hC_Ge_pos.le]

private def K_du_const {p : Model} (ip : IncomingParams p) : ℝ :=
  let C_s := 2 * (1 + (9 / 4 : ℝ) * (μ p 1)⁻¹)
  let C_m := ‖mulXCLM p ip.rp.fc.fb.hL‖
  let c_A := (5 / 12 : ℝ) * Real.sqrt (4 / 11)
  let gp := ip.rp.fc.fb.gp
  let K_G := ip.L_G_e * ip.R_inc + ip.C_Ge * ip.e_safe + 1
  2 * ((5 / 4 : ℝ) * ((gp.C₁ * gp.R_g * C_s + 1) * C_m * ip.L_F_e) / c_A +
    C_s * C_m * ip.L_F_e * Real.sqrt 2 + 1) * (ip.R_inc + K_G)

private lemma K_du_const_pos {p : Model} (ip : IncomingParams p) : 0 < K_du_const ip := by
  have hμ1 := mu_pos ip.rp.fc.fb.hL one_pos
  have := ip.rp.fc.fb.gp.hC₁_pos; have := ip.rp.fc.fb.gp.hR_pos
  have := norm_nonneg (mulXCLM p ip.rp.fc.fb.hL)
  have := ip.hL_F_e_ge; have := ip.hL_G_e_ge; have := ip.hC_Ge_pos; have := ip.hR_inc_pos
  have := ip.he_safe_pos
  unfold K_du_const; positivity

private lemma strip_bU_norm_le {p : Model} (ip : IncomingParams p) (n : ℕ)
    {b e : ℝ} {u v : X} (hb : 0 < b) (he : e ∈ Icc 0 ip.e_safe)
    (hu : ‖u‖ < ip.R_inc) (hv : ‖v‖ < ip.R_inc)
    (hU : ‖(buildChart ip.rp.fc n).lower v‖ < ip.R_inc)
    (hon : onLower p n (buildChart ip.rp.fc n) v)
    (hh_lo : b / 4 ≤ (buildChart ip.rp.fc n).height v)
    (hh_hi : (buildChart ip.rp.fc n).height v ≤ 2) :
    ‖duNeg1 ip.rp.fc n v (lapToNeg1 p v + invQCLM p (G p n e u v))‖ ≤ K_du_const ip / Real.sqrt b := by
  let C_s : ℝ := 2 * (1 + (9 / 4 : ℝ) * (μ p 1)⁻¹)
  let C_m : ℝ := ‖mulXCLM p ip.rp.fc.fb.hL‖
  let c_A : ℝ := (5 / 12 : ℝ) * Real.sqrt (4 / 11)
  let gp := ip.rp.fc.fb.gp
  let K_G : ℝ := ip.L_G_e * ip.R_inc + ip.C_Ge * ip.e_safe + 1
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hh_pos : 0 < (buildChart ip.rp.fc n).height v := lt_of_lt_of_le (by linarith only [hb]) hh_lo
  have harg : ‖lapToNeg1 p v + invQCLM p (G p n e u v)‖ ≤ ip.R_inc + K_G :=
    (norm_add_le _ _).trans (add_le_add ((norm_lapToNeg1_le p v).trans hv.le)
      ((norm_invQCLM_le p _).trans (norm_G_le_inc ip n he hu hv)))
  have hdu := norm_duNeg1_le ip.rp.fc n hon hh_pos (by linarith only [ip.hL_F_e_ge]) (norm_graphFv_le_ip ip n hU hv)
  have hsq_h_lo : Real.sqrt b / 2 ≤ Real.sqrt ((buildChart ip.rp.fc n).height v) :=
    (show Real.sqrt b / 2 = Real.sqrt (b / 4) by
      rw [Real.sqrt_div hb.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]) ▸
      Real.sqrt_le_sqrt hh_lo
  have hnum_nn : 0 ≤ (5 / 4 : ℝ) * ((gp.C₁ * gp.R_g * C_s + 1) * C_m * ip.L_F_e) / c_A +
      C_s * C_m * ip.L_F_e * Real.sqrt 2 + 1 := by
    have := gp.hC₁_pos; have := gp.hR_pos; have := norm_nonneg (mulXCLM p hL); have := ip.hL_F_e_ge; positivity
  have hnum : (5 / 4 : ℝ) * ((gp.C₁ * gp.R_g * C_s + 1) * C_m * ip.L_F_e) / c_A +
      C_s * C_m * ip.L_F_e * Real.sqrt ((buildChart ip.rp.fc n).height v) ≤
      (5 / 4 : ℝ) * ((gp.C₁ * gp.R_g * C_s + 1) * C_m * ip.L_F_e) / c_A +
      C_s * C_m * ip.L_F_e * Real.sqrt 2 + 1 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh_hi)
      (by have := norm_nonneg (mulXCLM p hL); have := ip.hL_F_e_ge; positivity : 0 ≤ C_s * C_m * ip.L_F_e)
    linarith only [h1]
  have hop : ‖duNeg1 ip.rp.fc n v‖ ≤
      2 * ((5 / 4 : ℝ) * ((gp.C₁ * gp.R_g * C_s + 1) * C_m * ip.L_F_e) / c_A +
        C_s * C_m * ip.L_F_e * Real.sqrt 2 + 1) / Real.sqrt b :=
    hdu.trans ((div_le_div₀ hnum_nn hnum (half_pos hsb) hsq_h_lo).trans_eq (by field_simp [hsb.ne']))
  exact ((duNeg1 ip.rp.fc n v).le_opNorm _).trans
    ((mul_le_mul hop harg (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [K_du_const]; ring))

private lemma strip_low_margin {b av : ℝ} (hb : 0 < b) (hav : av ∈ Icc ((2 / 5 : ℝ) * b) ((6 / 5 : ℝ) * b)) :
    |(-2 * Real.sqrt av) - (-(17 / 10 : ℝ) * Real.sqrt b)| ≤ (55 / 100 : ℝ) * Real.sqrt b := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hlo : (3 / 5 : ℝ) * Real.sqrt b ≤ Real.sqrt av := by
    have h1 : ((3 / 5 : ℝ) * Real.sqrt b) ^ 2 ≤ av := by
      rw [mul_pow, Real.sq_sqrt hb.le]; linarith [hav.1]
    exact (Real.sqrt_sq (by positivity)).symm.le.trans (Real.sqrt_le_sqrt h1)
  have hhi : Real.sqrt av ≤ (11 / 10 : ℝ) * Real.sqrt b := by
    have h1 : av ≤ ((11 / 10 : ℝ) * Real.sqrt b) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hb.le]; linarith [hav.2]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma strip_shift_ineq {p : Model} (ip : IncomingParams p) (n : ℕ)
    {r_F C_quad b_lo c_q C_1 C_2 b e : ℝ} {u v : X}
    (hF_sh : ∀ (n : ℕ) (e : ℝ) (U w v : X) (m : ℝ),
      e ∈ Icc 0 ip.e_safe → proj n U = U → proj n w = w →
      ‖U‖ < r_F → ‖U + w‖ < r_F → ‖v‖ < r_F →
      ‖F p n e (U + w) v - F p n 0 U v - m • w‖ ≤
        ip.C_Fe * e + |2 * avg U - m| * ‖w‖ +
        C_quad * (‖w‖ ^ 2 + (‖Q U‖ + ‖Q v‖ + (avg U) ^ 2 + |avg v|) * ‖w‖))
    (hlow_ap : ∀ (n : ℕ) {v : X}, onLower p n (buildChart ip.rp.fc n) v → ‖v‖ < ip.R_inc →
      avg v ∈ Ioo 0 b_lo → ‖Q v‖ ≤ c_q * avg v →
      |(buildChart ip.rp.fc n).low v + Real.sqrt (avg v)| ≤ C_1 * avg v + C_2 * ‖Q v‖ / Real.sqrt (avg v))
    (hC_quad : 0 < C_quad) (hC_1 : 0 < C_1) (hC_2 : 0 < C_2) (hc_q : 0 < c_q)
    (hb : 0 < b) (hb_lo : (6 / 5 : ℝ) * b < b_lo) (he : e ∈ Icc 0 ip.e_safe)
    (hproj_u : proj n u = u) (hon : onLower p n (buildChart ip.rp.fc n) v)
    (hv_lt : ‖v‖ < ip.R_inc) (hU_rF : ‖(buildChart ip.rp.fc n).lower v‖ < r_F)
    (hu_rF : ‖u‖ < r_F) (hv_rF : ‖v‖ < r_F)
    (hav : avg v ∈ Icc ((2 / 5 : ℝ) * b) ((6 / 5 : ℝ) * b))
    (hQv : ‖Q v‖ ≤ c_q * avg v)
    (hsmall_q : 2 * C_2 * (‖Q v‖ / avg v) ≤ (1 / 100 : ℝ))
    (hsmall_b : (2 * C_1 * (6 / 5 : ℝ) + C_quad * (ip.rp.fc.fb.gp.C_v * (6 / 5 : ℝ) * c_q +
      (6 / 5 : ℝ) * c_q + (2 * (6 / 5 : ℝ) + 2) + (6 / 5 : ℝ))) * Real.sqrt b ≤ (1 / 40 : ℝ))
    (hw_le : ‖u - (buildChart ip.rp.fc n).lower v‖ ≤ (1 / (20 * C_quad)) * Real.sqrt b) :
    ‖F p n e u v - F p n 0 ((buildChart ip.rp.fc n).lower v) v -
      (-(17 / 10 : ℝ) * Real.sqrt b) • (u - (buildChart ip.rp.fc n).lower v)‖ ≤
      (7 / 10 : ℝ) * Real.sqrt b * ‖u - (buildChart ip.rp.fc n).lower v‖ + ip.C_Fe * e := by
  let g := buildChart ip.rp.fc n; let hL := ip.rp.fc.fb.hL; let gp := ip.rp.fc.fb.gp
  let U := g.lower v; let w := u - U
  have hv_R : ‖v‖ < gp.R_g := by
    linarith [hv_lt, ip.hR_inc_le_V, ip.rp.hV_red_le_Vc, ip.rp.fc.hV_eq, ip.rp.fc.fb.hV₀_pos, ip.rp.fc.fb.hV₀_le, gp.hV_le_R]
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hav_pos : 0 < avg v := lt_of_lt_of_le (by linarith) hav.1
  have hU_proj : proj n U = U := proj_graphU hL gp n (g.low v) hv_R
  have hw_proj : proj n w = w := by
    change proj n (u - U) = u - U
    rw [← projCLM_eq_proj, map_sub, projCLM_eq_proj, projCLM_eq_proj, hproj_u, hU_proj]
  have hsh := hF_sh n e U w v (-(17 / 10 : ℝ) * Real.sqrt b) he hU_proj hw_proj hU_rF
    (by simpa [w] using hu_rF) hv_rF
  rw [show U + w = u by dsimp only [w]; abel] at hsh
  have hav_U : avg U = g.low v := avg_graphU hL gp n (g.low v) hv_R
  have hlow_err := hlow_ap n hon hv_lt ⟨hav_pos, lt_of_le_of_lt hav.2 hb_lo⟩ hQv
  have hsq_av_le : Real.sqrt (avg v) ≤ (6 / 5 : ℝ) * Real.sqrt b := by
    have : avg v ≤ ((6 / 5 : ℝ) * Real.sqrt b) ^ 2 := by rw [mul_pow, Real.sq_sqrt hb.le]; linarith only [hav.2, hb]
    exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by positivity))
  have hC1_le : 2 * C_1 * (6 / 5 : ℝ) * Real.sqrt b ≤ 1 / 40 := by
    have hC_nn : 0 ≤ C_quad * (gp.C_v * (6 / 5 : ℝ) * c_q + (6 / 5 : ℝ) * c_q + (2 * (6 / 5 : ℝ) + 2) + (6 / 5 : ℝ)) := by
      have := gp.hC_v_pos; positivity
    linarith only [hsmall_b, mul_nonneg hC_nn hsb.le]
  have hlow_e' : 2 * |g.low v + Real.sqrt (avg v)| ≤ (5 / 100 : ℝ) * Real.sqrt b := by
    have h1' : 2 * (C_1 * avg v) ≤ (1 / 40 : ℝ) * Real.sqrt b := by
      calc 2 * (C_1 * avg v) ≤ 2 * (C_1 * ((6 / 5 : ℝ) * b)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hav.2 hC_1.le) (by norm_num)
        _ = (2 * C_1 * (6 / 5 : ℝ) * Real.sqrt b) * Real.sqrt b := by
            rw [mul_assoc (2 * C_1 * (6 / 5 : ℝ)), Real.mul_self_sqrt hb.le]; ring
        _ ≤ (1 / 40 : ℝ) * Real.sqrt b := mul_le_mul_of_nonneg_right hC1_le hsb.le
    have h2' : 2 * (C_2 * ‖Q v‖ / Real.sqrt (avg v)) ≤ (1 / 40 : ℝ) * Real.sqrt b := by
      have hsq_p : 0 < Real.sqrt (avg v) := Real.sqrt_pos.mpr hav_pos
      rw [show C_2 * ‖Q v‖ / Real.sqrt (avg v) = C_2 * (‖Q v‖ / avg v) * Real.sqrt (avg v) by
        field_simp [hsq_p.ne', hav_pos.ne']; rw [Real.sq_sqrt hav_pos.le]]
      have hq := mul_le_mul_of_nonneg_left hsq_av_le (by positivity : 0 ≤ 2 * C_2 * (‖Q v‖ / avg v))
      have hq2 : (2 * C_2 * (‖Q v‖ / avg v)) * ((6 / 5 : ℝ) * Real.sqrt b) ≤ (1 / 100 : ℝ) * ((6 / 5 : ℝ) * Real.sqrt b) :=
        mul_le_mul_of_nonneg_right hsmall_q (by positivity)
      linarith only [hq, hq2, hsb]
    linarith only [hlow_err, h1', h2']
  have h2U_err : |2 * avg U - (-(17 / 10 : ℝ) * Real.sqrt b)| ≤ (60 / 100 : ℝ) * Real.sqrt b := by
    rw [hav_U]
    have htri : |2 * g.low v - (-(17 / 10 : ℝ) * Real.sqrt b)| ≤
        2 * |g.low v + Real.sqrt (avg v)| + |(-2 * Real.sqrt (avg v)) - (-(17 / 10 : ℝ) * Real.sqrt b)| := by
      have := abs_add_le (2 * (g.low v + Real.sqrt (avg v))) ((-2 * Real.sqrt (avg v)) - (-(17 / 10 : ℝ) * Real.sqrt b))
      rw [show 2 * (g.low v + Real.sqrt (avg v)) + ((-2 * Real.sqrt (avg v)) - (-(17 / 10 : ℝ) * Real.sqrt b)) =
        2 * g.low v - (-(17 / 10 : ℝ) * Real.sqrt b) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      exact this
    linarith only [htri, hlow_e', strip_low_margin hb hav]
  have hQU_bd : ‖Q U‖ ≤ gp.C_v * (6 / 5 : ℝ) * c_q * b := by
    have : Q U = graphFluct p hL gp n (g.low v) v := by
      change Q (flat (g.low v) + _) = _; rw [← QCLM_eq_Q, map_add, QCLM_eq_Q, QCLM_eq_Q]
      rw [show Q (flat (g.low v)) = 0 by simp [Q, avg, flat_apply], zero_add]
      change g.fluct (g.low v) v - flat (avg (g.fluct (g.low v) v)) = graphFluct p hL gp n (g.low v) v
      rw [show g.fluct (g.low v) v = graphFluct p hL gp n (g.low v) v from rfl,
        avg_graphFluct hL gp n (g.low v) hv_R, flat_zero, sub_zero]
    rw [this]; exact (norm_graphFluct_le_Q hL gp n (g.low v) hv_R).trans (by
      have := mul_le_mul_of_nonneg_left (hQv.trans (mul_le_mul_of_nonneg_left hav.2 hc_q.le)) gp.hC_v_pos.le
      linarith only [this])
  have hQv_bd : ‖Q v‖ ≤ (6 / 5 : ℝ) * c_q * b := by
    have := hQv.trans (mul_le_mul_of_nonneg_left hav.2 hc_q.le); linarith only [this]
  have hlow_sq : (g.low v) ^ 2 ≤ (2 * (6 / 5 : ℝ) + 2) * b := by
    have htri : |g.low v| ≤ Real.sqrt (avg v) + |g.low v + Real.sqrt (avg v)| := by
      have := abs_add_le (g.low v + Real.sqrt (avg v)) (-Real.sqrt (avg v))
      rw [show (g.low v + Real.sqrt (avg v)) + -Real.sqrt (avg v) = g.low v by ring, abs_neg,
        abs_of_nonneg (Real.sqrt_nonneg _)] at this; linarith only [this]
    have hsq_av : Real.sqrt (avg v) ^ 2 = avg v := Real.sq_sqrt hav_pos.le
    calc (g.low v) ^ 2 = |g.low v| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (avg v) + Real.sqrt b) ^ 2 := by
          have : |g.low v| ≤ Real.sqrt (avg v) + Real.sqrt b := by linarith only [htri, hlow_e', hsb]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ ≤ 2 * (Real.sqrt (avg v)) ^ 2 + 2 * (Real.sqrt b) ^ 2 := by
          nlinarith only [sq_nonneg (Real.sqrt (avg v) - Real.sqrt b)]
      _ ≤ (2 * (6 / 5 : ℝ) + 2) * b := by
          rw [hsq_av, Real.sq_sqrt hb.le]; linarith only [hav.2, hb]
  have hcoef_q : C_quad * (‖w‖ + (‖Q U‖ + ‖Q v‖ + (avg U) ^ 2 + |avg v|)) ≤ (10 / 100 : ℝ) * Real.sqrt b := by
    have h1 : C_quad * ‖w‖ ≤ (5 / 100 : ℝ) * Real.sqrt b := by
      have := mul_le_mul_of_nonneg_left hw_le hC_quad.le
      calc C_quad * ‖w‖ ≤ C_quad * ((1 / (20 * C_quad)) * Real.sqrt b) := this
        _ = (5 / 100 : ℝ) * Real.sqrt b := by field_simp [hC_quad.ne']; ring
    have h2 : C_quad * (‖Q U‖ + ‖Q v‖ + (avg U) ^ 2 + |avg v|) ≤ (5 / 100 : ℝ) * Real.sqrt b := by
      rw [hav_U, abs_of_pos hav_pos]
      have hsum : ‖Q U‖ + ‖Q v‖ + (g.low v) ^ 2 + avg v ≤
          (gp.C_v * (6 / 5 : ℝ) * c_q + (6 / 5 : ℝ) * c_q + (2 * (6 / 5 : ℝ) + 2) + (6 / 5 : ℝ)) * b := by
        linarith only [hQU_bd, hQv_bd, hlow_sq, hav.2]
      calc C_quad * (‖Q U‖ + ‖Q v‖ + (g.low v) ^ 2 + avg v)
          ≤ C_quad * (gp.C_v * (6 / 5 : ℝ) * c_q + (6 / 5 : ℝ) * c_q + (2 * (6 / 5 : ℝ) + 2) + (6 / 5 : ℝ)) * Real.sqrt b * Real.sqrt b := by
            rw [mul_assoc, mul_assoc, Real.mul_self_sqrt hb.le]
            exact mul_le_mul_of_nonneg_left hsum hC_quad.le
        _ ≤ (5 / 100 : ℝ) * Real.sqrt b := by
            have hC1 : 0 ≤ 2 * C_1 * (6 / 5 : ℝ) * Real.sqrt b := by positivity
            exact mul_le_mul_of_nonneg_right (by linarith only [hsmall_b, hC1]) hsb.le
    linarith only [h1, h2]
  have hcomb : |2 * avg U - (-(17 / 10 : ℝ) * Real.sqrt b)| * ‖w‖ +
      C_quad * (‖w‖ ^ 2 + (‖Q U‖ + ‖Q v‖ + (avg U) ^ 2 + |avg v|) * ‖w‖) ≤
      (7 / 10 : ℝ) * Real.sqrt b * ‖w‖ := by
    have heq : C_quad * (‖w‖ ^ 2 + (‖Q U‖ + ‖Q v‖ + (avg U) ^ 2 + |avg v|) * ‖w‖) =
        C_quad * (‖w‖ + (‖Q U‖ + ‖Q v‖ + (avg U) ^ 2 + |avg v|)) * ‖w‖ := by ring
    rw [heq]
    have := mul_le_mul_of_nonneg_right (add_le_add h2U_err hcoef_q) (norm_nonneg w)
    linarith only [this]
  linarith only [hsh, hcomb]

private lemma strip_boot_onLower {p : Model} (ip : IncomingParams p) (n : ℕ)
    {b c_q_s e δ_v r_min K_v : ℝ} {v : X} {r_orb : Contact} {t : ℝ}
    (hb_pos : 0 < b) (hKv_def : K_v = (11 / 10 : ℝ) + 2 * c_q_s + 1 / 10 + 1 / (8 * ip.rp.fc.fb.C_z + 1))
    (_hc_q_s : 0 < c_q_s) (hb_rmin : K_v * b < r_min / 2)
    (hrm_V : r_min ≤ ip.rp.V_red / 2) (hrm_Z : r_min ≤ ip.rp.Z_red / 2)
    (hδ_b16 : δ_v ≤ b / 16) (hδ_cq : δ_v ≤ c_q_s * b)
    (hδ_z : δ_v ≤ b / (32 * ip.rp.fc.fb.C_z + 1))
    (hproj : proj n v = v)
    (hrd : onLower p n (buildChart ip.rp.fc n) (r_orb.path (e * t)) ∧
      (3 / 8 : ℝ) * b ≤ (buildChart ip.rp.fc n).height (r_orb.path (e * t)) ∧
      ‖r_orb.path (e * t)‖ < ip.rp.V_red / 2 ∧
      ‖Q (r_orb.path (e * t))‖ < min (c_q_s * b) (ip.rp.Z_red / 2) ∧
      |(buildChart ip.rp.fc n).low (r_orb.path (e * t))| < ip.rp.A_red / 2 ∧
      avg (r_orb.path (e * t)) ∈ Icc ((1 / 2 : ℝ) * b) ((11 / 10 : ℝ) * b))
    (hdv : ‖v - r_orb.path (e * t)‖ ≤ δ_v) :
    let g := buildChart ip.rp.fc n
    avg v ∈ Icc ((2 / 5 : ℝ) * b) ((6 / 5 : ℝ) * b) ∧
    ‖Q v‖ ≤ 2 * c_q_s * b ∧
    ‖v‖ ≤ K_v * b ∧
    ‖v‖ < r_min / 2 ∧
    ‖v‖ < ip.rp.V_red ∧
    ‖Q v‖ < ip.rp.Z_red ∧
    onLower p n g v ∧
    b / 4 ≤ g.height v ∧
    |g.low v| < ip.rp.A_red := by
  let g := buildChart ip.rp.fc n
  have hdv_b16 : ‖v - r_orb.path (e * t)‖ ≤ b / 16 := hdv.trans hδ_b16
  have hdv_cq : ‖v - r_orb.path (e * t)‖ ≤ c_q_s * b := hdv.trans hδ_cq
  have hdv_z : ‖v - r_orb.path (e * t)‖ ≤ b / (32 * ip.rp.fc.fb.C_z + 1) := hdv.trans hδ_z
  have hav_diff : |avg v - avg (r_orb.path (e * t))| ≤ b / 16 :=
    (lp.norm_apply_le_norm (by simp) (v - r_orb.path (e * t)) 0).trans hdv_b16
  have hav_I : avg v ∈ Icc ((2 / 5 : ℝ) * b) ((6 / 5 : ℝ) * b) :=
    ⟨by linarith only [hrd.2.2.2.2.2.1, (abs_le.mp hav_diff).1, hb_pos],
     by linarith only [hrd.2.2.2.2.2.2, (abs_le.mp hav_diff).2, hb_pos]⟩
  have hQv_le_s : ‖Q v‖ ≤ 2 * c_q_s * b := by
    have h1 : ‖Q (v - r_orb.path (e * t))‖ ≤ c_q_s * b := (norm_Q_le _).trans hdv_cq
    have h2 : Q v = Q (r_orb.path (e * t)) + Q (v - r_orb.path (e * t)) := by
      rw [← QCLM_eq_Q, ← QCLM_eq_Q, ← QCLM_eq_Q, ← map_add]; congr 1; abel
    rw [h2]; exact (norm_add_le _ _).trans (by linarith only [hrd.2.2.2.1.trans_le (min_le_left _ _), h1])
  have hv_le : ‖v‖ ≤ K_v * b := by
    have h1 : ‖v‖ ≤ |avg v| + ‖Q v‖ := by
      calc ‖v‖ = ‖flat (avg v) + Q v‖ := by simp [Q]
        _ ≤ |avg v| + ‖Q v‖ := (norm_add_le _ _).trans_eq (by rw [FoldExit.Spectral.norm_flat])
    rw [abs_of_pos (by linarith only [hav_I.1, hb_pos] : 0 < avg v)] at h1
    have hcz : 0 ≤ 1 / (8 * ip.rp.fc.fb.C_z + 1) := by have := ip.rp.fc.fb.hC_z_pos; positivity
    rw [hKv_def]
    linarith only [h1, hav_I.2, hQv_le_s, mul_nonneg hcz hb_pos.le]
  have hv_norm : ‖v‖ < r_min / 2 := lt_of_le_of_lt hv_le hb_rmin
  have hv_Vred : ‖v‖ < ip.rp.V_red := by linarith only [hv_norm, hrm_V, ip.rp.hV_red_pos]
  have hQv_Zred : ‖Q v‖ < ip.rp.Z_red := by
    linarith only [(norm_Q_le v).trans hv_norm.le, hrm_Z, ip.rp.hZ_red_pos]
  have hht_diff : |g.height v - g.height (r_orb.path (e * t))| ≤ b / 8 := by
    have hrQ : ‖Q (r_orb.path (e * t))‖ < ip.rp.fc.Z_c :=
      lt_of_lt_of_le (hrd.2.2.2.1.trans_le (min_le_right _ _))
        ((by linarith only [ip.rp.hZ_red_pos] : ip.rp.Z_red / 2 ≤ ip.rp.Z_red).trans ip.rp.hZ_red_le_Zc)
    have hmin := hgt_min_lipschitz ip.rp.fc n (lt_of_lt_of_le hQv_Zred ip.rp.hZ_red_le_Zc) hrQ
    have hQd : ‖Q v - Q (r_orb.path (e * t))‖ ≤ b / (32 * ip.rp.fc.fb.C_z + 1) := by
      rw [← QCLM_eq_Q, ← QCLM_eq_Q, ← map_sub, QCLM_eq_Q]; exact (norm_Q_le _).trans hdv_z
    have h1 : 2 * ip.rp.fc.fb.C_z * ‖Q v - Q (r_orb.path (e * t))‖ ≤ b / 16 := by
      calc 2 * ip.rp.fc.fb.C_z * ‖Q v - Q (r_orb.path (e * t))‖
          ≤ 2 * ip.rp.fc.fb.C_z * (b / (32 * ip.rp.fc.fb.C_z + 1)) :=
            mul_le_mul_of_nonneg_left hQd (by have := ip.rp.fc.fb.hC_z_pos; positivity)
        _ ≤ b / 16 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by have := ip.rp.fc.fb.hC_z_pos; positivity) (by norm_num)]
            linarith only [hb_pos]
    change |(avg v - _) - (avg (r_orb.path (e * t)) - _)| ≤ b / 8
    rw [show (avg v - g.hgt (g.fold (Q v)) (Q v)) -
          (avg (r_orb.path (e * t)) - g.hgt (g.fold (Q (r_orb.path (e * t)))) (Q (r_orb.path (e * t)))) =
        (avg v - avg (r_orb.path (e * t))) -
          (g.hgt (g.fold (Q v)) (Q v) - g.hgt (g.fold (Q (r_orb.path (e * t)))) (Q (r_orb.path (e * t)))) by ring]
    exact (abs_sub _ _).trans (by linarith only [hav_diff, hmin.trans h1, hb_pos])
  have hh_lo : b / 4 ≤ g.height v := by linarith only [hrd.2.1, (abs_le.mp hht_diff).1]
  obtain ⟨hon, hal⟩ := onLower_of_height_nonneg ip.rp n hproj hv_Vred hQv_Zred (by linarith only [hh_lo, hb_pos])
  exact ⟨hav_I, hQv_le_s, hv_le, hv_norm, hv_Vred, hQv_Zred, hon, hh_lo, hal⟩

private lemma strip_boot_props {p : Model} (ip : IncomingParams p) (n : ℕ)
    {r_G2 r_F b_lo c_q C_1 C_2 c_q_eff c_q_s c_r K_v K_U r_min b e δ_v t : ℝ}
    {u v : X} {r_orb : Contact}
    (hr_G2_le : r_G2 ≤ ip.R_inc) (hr_F_le : r_F ≤ ip.R_inc / 2)
    (hC_1 : 0 < C_1) (hC_2 : 0 < C_2) (_hc_q : 0 < c_q) (hc_q_eff : 0 < c_q_eff)
    (hc_q_s_def : c_q_s = c_q_eff / 10) (hce_q : c_q_eff ≤ c_q)
    (hce_2 : c_q_eff ≤ 1 / (400 * C_2)) (hce_z : c_q_eff ≤ 1 / (4 * ip.rp.fc.fb.C_z + 1))
    (hc_r : 0 < c_r) (hKv_def : K_v = (11 / 10 : ℝ) + 2 * c_q_s + 1 / 10 + 1 / (8 * ip.rp.fc.fb.C_z + 1))
    (hKU_def : K_U = 2 + 2 * ip.rp.fc.fb.gp.C_v * K_v + 2 * c_r)
    (hr_min : 0 < r_min)
    (hrm_G2 : r_min ≤ r_G2) (hrm_F : r_min ≤ r_F)
    (hrm_V : r_min ≤ ip.rp.V_red / 2) (hrm_Z : r_min ≤ ip.rp.Z_red / 2)
    (hrm_A : r_min ≤ ip.rp.fc.fb.gp.A_g)
    (hb_pos : 0 < b) (hb_1 : b ≤ 1) (hb_blo : (6 / 5 : ℝ) * b < b_lo)
    (hsmall_b1 : 2 * C_1 * (6 / 5 : ℝ) * Real.sqrt b ≤ (1 / 40 : ℝ))
    (hb_rmin : K_v * b < r_min / 2) (hsb_rmin : K_U * Real.sqrt b < r_min / 4)
    (hδ_b16 : δ_v ≤ b / 16) (hδ_cq : δ_v ≤ c_q_s * b)
    (hδ_z : δ_v ≤ b / (32 * ip.rp.fc.fb.C_z + 1))
    (hlow_ap : ∀ (n : ℕ) {v : X}, onLower p n (buildChart ip.rp.fc n) v → ‖v‖ < ip.R_inc →
      avg v ∈ Ioo 0 b_lo → ‖Q v‖ ≤ c_q * avg v →
      |(buildChart ip.rp.fc n).low v + Real.sqrt (avg v)| ≤ C_1 * avg v + C_2 * ‖Q v‖ / Real.sqrt (avg v))
    (hproj : proj n v = v)
    (hrd : onLower p n (buildChart ip.rp.fc n) (r_orb.path (e * t)) ∧
      (3 / 8 : ℝ) * b ≤ (buildChart ip.rp.fc n).height (r_orb.path (e * t)) ∧
      ‖r_orb.path (e * t)‖ < ip.rp.V_red / 2 ∧
      ‖Q (r_orb.path (e * t))‖ < min (c_q_s * b) (ip.rp.Z_red / 2) ∧
      |(buildChart ip.rp.fc n).low (r_orb.path (e * t))| < ip.rp.A_red / 2 ∧
      avg (r_orb.path (e * t)) ∈ Icc ((1 / 2 : ℝ) * b) ((11 / 10 : ℝ) * b))
    (hdv : ‖v - r_orb.path (e * t)‖ ≤ δ_v)
    (hdw : ‖u - (buildChart ip.rp.fc n).lower v‖ ≤ 2 * c_r * Real.sqrt b) :
    let g := buildChart ip.rp.fc n
    ‖u‖ < r_G2 ∧ ‖v‖ < r_G2 ∧ ‖g.lower v‖ < ip.R_inc ∧
    ‖u‖ < r_F ∧ ‖v‖ < r_F ∧ ‖g.lower v‖ < r_F ∧
    onLower p n g v ∧ b / 4 ≤ g.height v ∧ g.height v ≤ 2 ∧
    ‖v‖ < ip.rp.V_red ∧ ‖Q v‖ < ip.rp.Z_red ∧ |g.low v| < ip.rp.A_red ∧
    avg v ∈ Icc ((2 / 5 : ℝ) * b) ((6 / 5 : ℝ) * b) ∧
    ‖Q v‖ ≤ c_q * avg v ∧ 2 * C_2 * (‖Q v‖ / avg v) ≤ (1 / 100 : ℝ) ∧
    |avg u| < ip.rp.fc.fb.gp.A_g := by
  let gp := ip.rp.fc.fb.gp; let hL := ip.rp.fc.fb.hL; let g := buildChart ip.rp.fc n
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hc_q_s : 0 < c_q_s := by rw [hc_q_s_def]; positivity
  obtain ⟨hav_I, hQv_le_s, hv_le, hv_norm, hv_Vred, hQv_Zred, hon, hh_lo, hal⟩ :=
    strip_boot_onLower ip n hb_pos hKv_def hc_q_s hb_rmin hrm_V hrm_Z hδ_b16 hδ_cq hδ_z hproj hrd hdv
  have hQv_cqe : ‖Q v‖ ≤ c_q_eff * avg v := by
    have : 2 * c_q_s * b = (1 / 5 : ℝ) * c_q_eff * b := by rw [hc_q_s_def]; ring
    rw [this] at hQv_le_s
    nlinarith only [hQv_le_s, hav_I.1, hc_q_eff, hb_pos]
  have hQv_cq : ‖Q v‖ ≤ c_q * avg v :=
    hQv_cqe.trans (mul_le_mul_of_nonneg_right hce_q (by linarith only [hav_I.1, hb_pos]))
  have hsm_q : 2 * C_2 * (‖Q v‖ / avg v) ≤ (1 / 100 : ℝ) := by
    have hav_p : 0 < avg v := by linarith only [hav_I.1, hb_pos]
    have hrat : ‖Q v‖ / avg v ≤ c_q_eff := (div_le_iff₀ hav_p).mpr hQv_cqe
    calc 2 * C_2 * (‖Q v‖ / avg v) ≤ 2 * C_2 * (1 / (400 * C_2)) :=
          mul_le_mul_of_nonneg_left (hrat.trans hce_2) (by positivity)
      _ = 1 / 200 := by field_simp [hC_2.ne']; ring
      _ ≤ 1 / 100 := by norm_num
  have hv_rG2 : ‖v‖ < r_G2 := by linarith only [hv_norm, hrm_G2, hr_min]
  have hv_rF : ‖v‖ < r_F := by linarith only [hv_norm, hrm_F, hr_min]
  have hh_hi : g.height v ≤ 2 := by
    have hmin := hgt_min_lipschitz ip.rp.fc n (z₂ := 0)
      (lt_of_lt_of_le hQv_Zred ip.rp.hZ_red_le_Zc) (by rw [norm_zero]; exact ip.rp.fc.hZ_pos)
    have hok := chartOK_buildChart ip.rp.fc n (B := ⟨0, 0, 0, 0⟩) (by simpa using ip.rp.fc.hA_pos) ip.rp.fc.hV_pos
    rw [hok.2.2.2.1, hok.2.2.2.2.1, sub_zero, sub_zero] at hmin
    have hcz_b : 2 * ip.rp.fc.fb.C_z * (2 * c_q_s * b) ≤ 1 / 2 := by
      have h1 : 4 * ip.rp.fc.fb.C_z * c_q_s ≤ 1 / 10 := by
        have hfrac : 4 * ip.rp.fc.fb.C_z * (1 / (4 * ip.rp.fc.fb.C_z + 1)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by have := ip.rp.fc.fb.hC_z_pos; positivity)]; linarith only []
        have hmul := mul_le_mul_of_nonneg_left hce_z (by have := ip.rp.fc.fb.hC_z_pos; positivity : 0 ≤ 4 * ip.rp.fc.fb.C_z)
        rw [hc_q_s_def]; linarith only [hmul, hfrac]
      nlinarith only [h1, hb_1, hb_pos]
    have hmin_b : |g.hgt (g.fold (Q v)) (Q v)| ≤ 1 / 2 :=
      hmin.trans ((mul_le_mul_of_nonneg_left hQv_le_s (by have := ip.rp.fc.fb.hC_z_pos; positivity)).trans hcz_b)
    change avg v - _ ≤ 2; linarith only [hav_I.2, hb_1, (abs_le.mp hmin_b).1]
  have hlow_abs : |g.low v| ≤ 2 * Real.sqrt b := by
    have hle := hlow_ap n hon (lt_of_lt_of_le hv_rG2 hr_G2_le)
      ⟨by linarith only [hav_I.1, hb_pos], lt_of_le_of_lt hav_I.2 hb_blo⟩ hQv_cq
    have hsq_av : Real.sqrt (avg v) ≤ (6 / 5 : ℝ) * Real.sqrt b := by
      have : avg v ≤ ((6 / 5 : ℝ) * Real.sqrt b) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hb_pos.le]; linarith only [hav_I.2, hb_pos]
      exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by positivity))
    have htri : |g.low v| ≤ Real.sqrt (avg v) + |g.low v + Real.sqrt (avg v)| := by
      have := abs_add_le (g.low v + Real.sqrt (avg v)) (-Real.sqrt (avg v))
      rw [show (g.low v + Real.sqrt (avg v)) + -Real.sqrt (avg v) = g.low v by ring, abs_neg,
        abs_of_nonneg (Real.sqrt_nonneg _)] at this; linarith only [this]
    have h1 : C_1 * avg v ≤ (1 / 20 : ℝ) * Real.sqrt b := by
      calc C_1 * avg v ≤ C_1 * ((6 / 5 : ℝ) * b) := mul_le_mul_of_nonneg_left hav_I.2 hC_1.le
        _ = (C_1 * (6 / 5 : ℝ) * Real.sqrt b) * Real.sqrt b := by
            rw [show (C_1 * (6 / 5 : ℝ) * Real.sqrt b) * Real.sqrt b =
              C_1 * ((6 / 5 : ℝ) * (Real.sqrt b * Real.sqrt b)) by ring, Real.mul_self_sqrt hb_pos.le]
        _ ≤ (1 / 20 : ℝ) * Real.sqrt b := mul_le_mul_of_nonneg_right
            (by linarith only [hsmall_b1, mul_nonneg (mul_nonneg hC_1.le (by norm_num : (0 : ℝ) ≤ 6 / 5)) hsb.le]) hsb.le
    have h2 : C_2 * ‖Q v‖ / Real.sqrt (avg v) ≤ (1 / 10 : ℝ) * Real.sqrt b := by
      have hav_p : 0 < avg v := by linarith only [hav_I.1, hb_pos]
      have hsq_p : 0 < Real.sqrt (avg v) := Real.sqrt_pos.mpr hav_p
      rw [show C_2 * ‖Q v‖ / Real.sqrt (avg v) = C_2 * (‖Q v‖ / avg v) * Real.sqrt (avg v) by
        field_simp [hsq_p.ne', hav_p.ne']; rw [Real.sq_sqrt hav_p.le]]
      calc C_2 * (‖Q v‖ / avg v) * Real.sqrt (avg v)
          ≤ (1 / 200 : ℝ) * ((6 / 5 : ℝ) * Real.sqrt b) :=
            mul_le_mul (by linarith only [hsm_q]) hsq_av (Real.sqrt_nonneg _) (by positivity)
        _ ≤ (1 / 10 : ℝ) * Real.sqrt b := by linarith only [hsb]
    linarith only [htri, hsq_av, hle, h1, h2, hsb]
  have hU_bound : ‖g.lower v‖ ≤ (2 + 2 * gp.C_v * K_v) * Real.sqrt b := by
    have hv_R : ‖v‖ < gp.R_g := by
      linarith only [lt_of_lt_of_le hv_rG2 hr_G2_le, ip.hR_inc_le_V, ip.rp.hV_red_le_Vc,
        ip.rp.fc.hV_eq, ip.rp.fc.fb.hV₀_pos, ip.rp.fc.fb.hV₀_le, gp.hV_le_R]
    have h1 : ‖g.lower v‖ ≤ |g.low v| + gp.C_v * ‖Q v‖ := by
      change ‖flat (g.low v) + graphFluct p hL gp n (g.low v) v‖ ≤ _
      exact (norm_add_le _ _).trans (by rw [FoldExit.Spectral.norm_flat]; linarith only [norm_graphFluct_le_Q hL gp n (g.low v) hv_R])
    have h2 : gp.C_v * ‖Q v‖ ≤ 2 * gp.C_v * K_v * Real.sqrt b := by
      have hQv_le : ‖Q v‖ ≤ K_v * b := (norm_Q_le _).trans hv_le
      have hsb1 : Real.sqrt b ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hb_1
      have hKv_nn : 0 ≤ gp.C_v * K_v := by
        rw [hKv_def]; have := gp.hC_v_pos; have := ip.rp.fc.fb.hC_z_pos; positivity
      calc gp.C_v * ‖Q v‖ ≤ gp.C_v * (K_v * b) := mul_le_mul_of_nonneg_left hQv_le gp.hC_v_pos.le
        _ = gp.C_v * K_v * Real.sqrt b * Real.sqrt b := by
            rw [show gp.C_v * K_v * Real.sqrt b * Real.sqrt b =
              gp.C_v * (K_v * (Real.sqrt b * Real.sqrt b)) by ring, Real.mul_self_sqrt hb_pos.le]
        _ ≤ gp.C_v * K_v * Real.sqrt b * 1 := mul_le_mul_of_nonneg_left hsb1 (mul_nonneg hKv_nn hsb.le)
        _ ≤ 2 * gp.C_v * K_v * Real.sqrt b := by linarith only [mul_nonneg hKv_nn hsb.le]
    linarith only [h1, hlow_abs, h2]
  have hU_min : ‖g.lower v‖ < r_min / 4 := by
    have : ‖g.lower v‖ ≤ K_U * Real.sqrt b := by rw [hKU_def]; linarith only [hU_bound, mul_nonneg hc_r.le hsb.le]
    exact lt_of_le_of_lt this hsb_rmin
  have hU_rF : ‖g.lower v‖ < r_F := by linarith only [hU_min, hrm_F, hr_min]
  have hU_inc : ‖g.lower v‖ < ip.R_inc := by linarith only [hU_rF, hr_F_le, ip.hR_inc_pos]
  have hu_min : ‖u‖ < r_min / 4 := by
    have htri : ‖u‖ ≤ ‖g.lower v‖ + ‖u - g.lower v‖ := by
      have := norm_add_le (g.lower v) (u - g.lower v); simpa [add_sub_cancel] using this
    have : ‖u‖ ≤ K_U * Real.sqrt b := by rw [hKU_def]; linarith only [htri, hU_bound, hdw]
    exact lt_of_le_of_lt this hsb_rmin
  have hu_rG2 : ‖u‖ < r_G2 := by linarith only [hu_min, hrm_G2, hr_min]
  have hu_rF : ‖u‖ < r_F := by linarith only [hu_min, hrm_F, hr_min]
  have hav_u : |avg u| < gp.A_g :=
    lt_of_le_of_lt (lp.norm_apply_le_norm (by simp) u 0) (by linarith only [hu_min, hrm_A, hr_min])
  exact ⟨hu_rG2, hv_rG2, hU_inc, hu_rF, hv_rF, hU_rF, hon, hh_lo, hh_hi, hv_Vred, hQv_Zred, hal, hav_I, hQv_cq, hsm_q, hav_u⟩

private lemma strip_boot_run_on {p : Model} (ip : IncomingParams p) (n : ℕ)
    {r_G2 r_F C_quad b_lo c_q C_1 C_2 c_q_s c_r b e T t_1 : ℝ}
    {u₀ v₀ : X} {u v : ℝ → X} {r_orb : Contact}
    (hr_G2_le : r_G2 ≤ ip.R_inc)
    (hC_quad : 0 < C_quad) (hC_1 : 0 < C_1) (hC_2 : 0 < C_2) (hc_q : 0 < c_q)
    (hc_r_def : c_r = 1 / (40 * C_quad))
    (hF_sh : ∀ (n : ℕ) (e : ℝ) (U w v : X) (m : ℝ), e ∈ Icc 0 ip.e_safe → proj n U = U → proj n w = w →
      ‖U‖ < r_F → ‖U + w‖ < r_F → ‖v‖ < r_F →
      ‖F p n e (U + w) v - F p n 0 U v - m • w‖ ≤
        ip.C_Fe * e + |2 * avg U - m| * ‖w‖ + C_quad * (‖w‖ ^ 2 + (‖Q U‖ + ‖Q v‖ + (avg U) ^ 2 + |avg v|) * ‖w‖))
    (hlow_ap : ∀ (n : ℕ) {v : X}, onLower p n (buildChart ip.rp.fc n) v → ‖v‖ < ip.R_inc →
      avg v ∈ Ioo 0 b_lo → ‖Q v‖ ≤ c_q * avg v →
      |(buildChart ip.rp.fc n).low v + Real.sqrt (avg v)| ≤ C_1 * avg v + C_2 * ‖Q v‖ / Real.sqrt (avg v))
    (hb_pos : 0 < b) (hb_max : b < ip.rp.b_max) (hb_blo : (6 / 5 : ℝ) * b < b_lo)
    (hsmall_b : (2 * C_1 * (6 / 5 : ℝ) + C_quad * (ip.rp.fc.fb.gp.C_v * (6 / 5 : ℝ) * c_q +
      (6 / 5 : ℝ) * c_q + (2 * (6 / 5 : ℝ) + 2) + (6 / 5 : ℝ))) * Real.sqrt b ≤ (1 / 40 : ℝ))
    (hred : reduced p n (buildChart ip.rp.fc n) r_orb v₀) (hr_T : b / 2 ≤ r_orb.T)
    (hred_dom : ∀ θ ∈ Icc 0 (b / 2),
      onLower p n (buildChart ip.rp.fc n) (r_orb.path θ) ∧
      (3 / 8 : ℝ) * b ≤ (buildChart ip.rp.fc n).height (r_orb.path θ) ∧
      ‖r_orb.path θ‖ < ip.rp.V_red / 2 ∧
      ‖Q (r_orb.path θ)‖ < min (c_q_s * b) (ip.rp.Z_red / 2) ∧
      |(buildChart ip.rp.fc n).low (r_orb.path θ)| < ip.rp.A_red / 2 ∧
      avg (r_orb.path θ) ∈ Icc ((1 / 2 : ℝ) * b) ((11 / 10 : ℝ) * b))
    (he_safe : e ∈ Ioo 0 ip.e_safe) (hT : 0 < T) (hTe : e * T ≤ b / 2)
    (hmu : mild p n 1 0 (Icc 0 T) u₀ (fun t => F p n e (u t) (v t)) u)
    (hmv : mild p n e 0 (Icc 0 T) v₀ (fun t => e • G p n e (u t) (v t)) v)
    (hinit : ‖u₀ - (buildChart ip.rp.fc n).lower v₀‖ ≤ c_r * Real.sqrt b)
    (ht_1 : t_1 ∈ Icc 0 T)
    (hprops : ∀ t ∈ Icc 0 t_1,
      let g := buildChart ip.rp.fc n
      ‖u t‖ < r_G2 ∧ ‖v t‖ < r_G2 ∧ ‖g.lower (v t)‖ < ip.R_inc ∧
      ‖u t‖ < r_F ∧ ‖v t‖ < r_F ∧ ‖g.lower (v t)‖ < r_F ∧
      onLower p n g (v t) ∧ b / 4 ≤ g.height (v t) ∧ g.height (v t) ≤ 2 ∧
      ‖v t‖ < ip.rp.V_red ∧ ‖Q (v t)‖ < ip.rp.Z_red ∧ |g.low (v t)| < ip.rp.A_red ∧
      avg (v t) ∈ Icc ((2 / 5 : ℝ) * b) ((6 / 5 : ℝ) * b) ∧
      ‖Q (v t)‖ ≤ c_q * avg (v t) ∧ 2 * C_2 * (‖Q (v t)‖ / avg (v t)) ≤ (1 / 100 : ℝ) ∧
      |avg (u t)| < ip.rp.fc.fb.gp.A_g)
    (hok : ∀ t ∈ Icc 0 t_1, ‖u t - (buildChart ip.rp.fc n).lower (v t)‖ ≤ 2 * c_r * Real.sqrt b) :
    let g := buildChart ip.rp.fc n
    let C_w := (ip.C_Fe + K_du_const ip / Real.sqrt b) / Real.sqrt b
    let L_sl := ip.rp.C_slow_L / Real.sqrt (b / 4)
    let C_v := Real.exp (L_sl * (b / 2)) *
      ((b / 2) * (ip.C_Ge + ip.L_G_e * C_w) + (ip.L_G_e / Real.sqrt b) * (c_r * Real.sqrt b))
    ∀ t ∈ Icc 0 t_1,
      ‖u t - g.lower (v t)‖ ≤ Real.exp (-Real.sqrt b * t) * ‖u₀ - g.lower v₀‖ + C_w * e ∧
      ‖v t - r_orb.path (e * t)‖ ≤ C_v * e := by
  let g := buildChart ip.rp.fc n
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hc_r : 0 < c_r := by rw [hc_r_def]; positivity
  by_cases ht10 : t_1 = 0
  · dsimp only; rw [ht10]; intro t ht; have : t = 0 := le_antisymm ht.2 ht.1; subst this
    have hp0 : r_orb.path 0 = v₀ := by
      have h0 : proj n (v 0) = v 0 := (hmv.2.2 0 ⟨le_rfl, hT.le⟩).1
      rw [hmv.1] at h0; rw [hred.2.1.1, h0]
    simp only [mul_zero, Real.exp_zero, one_mul, hmu.1, hmv.1, hp0, sub_self, norm_zero]
    have hCw_nn : 0 ≤ (ip.C_Fe + K_du_const ip / Real.sqrt b) / Real.sqrt b := by
      have := ip.hC_Fe_pos; have := K_du_const_pos ip; positivity
    have hCv_nn : 0 ≤ Real.exp (ip.rp.C_slow_L / Real.sqrt (b / 4) * (b / 2)) *
        ((b / 2) * (ip.C_Ge + ip.L_G_e * ((ip.C_Fe + K_du_const ip / Real.sqrt b) / Real.sqrt b)) +
          ip.L_G_e / Real.sqrt b * (c_r * Real.sqrt b)) := by
      have := ip.hC_Ge_pos; have := ip.hL_G_e_ge; have := Real.exp_pos (ip.rp.C_slow_L / Real.sqrt (b / 4) * (b / 2)); positivity
    exact ⟨by linarith only [norm_nonneg (u₀ - g.lower v₀), mul_nonneg hCw_nn he_safe.1.le],
           mul_nonneg hCv_nn he_safe.1.le⟩
  · have ht1_pos : 0 < t_1 := lt_of_le_of_ne ht_1.1 (Ne.symm ht10)
    have hsub : Icc 0 t_1 ⊆ Icc 0 T := Icc_subset_Icc_right ht_1.2
    have hbd1 : ∀ t ∈ Icc 0 t_1, ‖u t‖ < ip.R_inc ∧ ‖v t‖ < ip.R_inc := fun t ht =>
      ⟨lt_of_lt_of_le (hprops t ht).1 hr_G2_le, lt_of_lt_of_le (hprops t ht).2.1 hr_G2_le⟩
    have hU_lt1 : ∀ t ∈ Icc 0 t_1, ‖g.lower (v t)‖ < ip.R_inc := fun t ht => (hprops t ht).2.2.1
    have hon1 : ∀ t ∈ Icc 0 t_1, onLower p n g (v t) ∧ b / 4 ≤ g.height (v t) ∧
        ‖v t‖ < ip.rp.V_red ∧ ‖Q (v t)‖ < ip.rp.Z_red ∧ |g.low (v t)| < ip.rp.A_red :=
      fun t ht => ⟨(hprops t ht).2.2.2.2.2.2.1, (hprops t ht).2.2.2.2.2.2.2.1,
        (hprops t ht).2.2.2.2.2.2.2.2.2.1, (hprops t ht).2.2.2.2.2.2.2.2.2.2.1, (hprops t ht).2.2.2.2.2.2.2.2.2.2.2.1⟩
    have hred_d1 : ∀ θ ∈ Icc 0 (b / 2), onLower p n g (r_orb.path θ) ∧ b / 4 ≤ g.height (r_orb.path θ) ∧
        ‖r_orb.path θ‖ < ip.rp.V_red ∧ ‖Q (r_orb.path θ)‖ < ip.rp.Z_red ∧ |g.low (r_orb.path θ)| < ip.rp.A_red :=
      fun θ hθ => let h := hred_dom θ hθ
        ⟨h.1, by linarith only [h.2.1, hb_pos], by linarith only [h.2.2.1, ip.rp.hV_red_pos],
          by linarith only [h.2.2.2.1.trans_le (min_le_right _ _), ip.rp.hZ_red_pos], by linarith only [h.2.2.2.2, ip.rp.hA_red_pos]⟩
    have hmu1 := mild_mono hmu hsub
    have hmv1 := mild_mono hmv hsub
    have hG_c1 : ContinuousOn (fun t => G p n e (u t) (v t)) (Icc 0 t_1) :=
      contOn_of_lip2 (lt_of_lt_of_le one_pos ip.hL_G_e_ge) hmu1.2.1 hmv1.2.1 fun r hr s hs =>
        ip.hG_lip n e ⟨he_safe.1.le, he_safe.2.le⟩ _ _ _ _ (hbd1 r hr).1 (hbd1 r hr).2 (hbd1 s hs).1 (hbd1 s hs).2
    have hbU_c1 : ContinuousOn (fun t => duNeg1 ip.rp.fc n (v t)
        (lapToNeg1 p (v t) + invQCLM p (G p n e (u t) (v t)))) (Icc 0 t_1) :=
      continuousOn_duNeg1_src ip n hmv1.2.1
        (((lapToNeg1 p).continuous.comp_continuousOn hmv1.2.1).add
          ((invQCLM p).continuous.comp_continuousOn hG_c1))
        (fun t ht => ⟨(hon1 t ht).1, lt_of_lt_of_le (by linarith only [hb_pos]) (hon1 t ht).2.1⟩) hU_lt1 (fun t ht => (hbd1 t ht).2)
    have hstr := strip_bounds ip hb_pos hb_max hred he_safe ht1_pos
      ((mul_le_mul_of_nonneg_left ht_1.2 he_safe.1.le).trans hTe) hmu1 hmv1 hbd1 hU_lt1 hon1 hred_d1 hr_T
      (div_nonneg (K_du_const_pos ip).le hsb.le) (fun t ht => ⟨
        strip_shift_ineq ip n hF_sh hlow_ap hC_quad hC_1 hC_2 hc_q hb_pos hb_blo ⟨he_safe.1.le, he_safe.2.le⟩
          (hmu1.2.2 t ht).1 (hprops t ht).2.2.2.2.2.2.1 (hbd1 t ht).2 (hprops t ht).2.2.2.2.2.1
          (hprops t ht).2.2.2.1 (hprops t ht).2.2.2.2.1
          (hprops t ht).2.2.2.2.2.2.2.2.2.2.2.2.1 (hprops t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (hprops t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsmall_b
          ((hok t ht).trans_eq (by rw [hc_r_def]; field_simp [hC_quad.ne']; ring)),
        strip_bU_norm_le ip n hb_pos ⟨he_safe.1.le, he_safe.2.le⟩ (hbd1 t ht).1 (hbd1 t ht).2 (hU_lt1 t ht)
          (hprops t ht).2.2.2.2.2.2.1 (hprops t ht).2.2.2.2.2.2.2.1 (hprops t ht).2.2.2.2.2.2.2.2.1⟩) hbU_c1
    dsimp only
    intro t ht
    have hst := hstr t ht
    refine ⟨hst.1, hst.2.trans ?_⟩
    have := ip.hL_G_e_ge; have := he_safe.1.le; have := hsb.le
    gcongr

/-- Unconditional strip tracking (eq. 4.2) on `[0, T]` (`e * T ≤ b / 2`), discharging all
hypotheses of `TrackingStrip.strip_bounds` via a `sInf` continuity bootstrap. -/
theorem strip_bounds_bootstrap {p : Model} (ip : IncomingParams p) (ha : admissible p)
    {r_G2 : ℝ} (hr_G2 : 0 < r_G2) (hr_G2_le : r_G2 ≤ ip.R_inc) :
    ∃ b_strip > (0 : ℝ), b_strip ≤ ip.rp.b_max ∧
    ∃ c_r > (0 : ℝ), ∃ c_q_s > (0 : ℝ), ∃ M_du > (0 : ℝ),
      ∀ b ∈ Ioo 0 b_strip,
        let C_w := (ip.C_Fe + M_du / Real.sqrt b) / Real.sqrt b
        let L_sl := ip.rp.C_slow_L / Real.sqrt (b / 4)
        let C_v := Real.exp (L_sl * (b / 2)) *
          ((b / 2) * (ip.C_Ge + ip.L_G_e * C_w) + (ip.L_G_e / Real.sqrt b) * (c_r * Real.sqrt b))
        ∃ e_strip > (0 : ℝ), e_strip ≤ ip.e_safe ∧
          ∀ (n : ℕ) {e T : ℝ} {u₀ v₀ : X} {u v : ℝ → X} {r_orb : Contact},
            reduced p n (buildChart ip.rp.fc n) r_orb v₀ →
            b / 2 ≤ r_orb.T →
            (∀ θ ∈ Icc 0 (b / 2),
              onLower p n (buildChart ip.rp.fc n) (r_orb.path θ) ∧
              (3 / 8 : ℝ) * b ≤ (buildChart ip.rp.fc n).height (r_orb.path θ) ∧
              ‖r_orb.path θ‖ < ip.rp.V_red / 2 ∧
              ‖Q (r_orb.path θ)‖ < min (c_q_s * b) (ip.rp.Z_red / 2) ∧
              |(buildChart ip.rp.fc n).low (r_orb.path θ)| < ip.rp.A_red / 2 ∧
              avg (r_orb.path θ) ∈ Icc ((1 / 2 : ℝ) * b) ((11 / 10 : ℝ) * b)) →
            e ∈ Ioo 0 e_strip → 0 < T → e * T ≤ b / 2 →
            mild p n 1 0 (Icc 0 T) u₀ (fun t => F p n e (u t) (v t)) u →
            mild p n e 0 (Icc 0 T) v₀ (fun t => e • G p n e (u t) (v t)) v →
            ‖u₀ - (buildChart ip.rp.fc n).lower v₀‖ ≤ c_r * Real.sqrt b →
            let g := buildChart ip.rp.fc n
            ∀ t ∈ Icc 0 T,
              ‖u t‖ < r_G2 ∧ ‖v t‖ < r_G2 ∧ ‖g.lower (v t)‖ < ip.R_inc ∧
              onLower p n g (v t) ∧ b / 4 ≤ g.height (v t) ∧
              ‖v t‖ < ip.rp.V_red ∧ ‖Q (v t)‖ < ip.rp.Z_red ∧ |g.low (v t)| < ip.rp.A_red ∧
              |avg (u t)| < ip.rp.fc.fb.gp.A_g ∧
              ‖u t - g.lower (v t)‖ ≤ Real.exp (-Real.sqrt b * t) * ‖u₀ - g.lower v₀‖ + C_w * e ∧
              ‖v t - r_orb.path (e * t)‖ ≤ C_v * e := by
  obtain ⟨r_F, hr_F, hr_F_le, C_quad, hC_quad, hF_sh⟩ := F_diff_shift_bound ip ha
  obtain ⟨b_lo, hb_lo, _, c_q, hc_q, C_1, hC_1, C_2, hC_2, hlow_ap⟩ := low_approx_neg_sqrt ip ha
  let gp := ip.rp.fc.fb.gp; let hL := ip.rp.fc.fb.hL
  let c_r := 1 / (40 * C_quad)
  have hc_r : 0 < c_r := by positivity
  let c_q_eff := min c_q (min (1 / (400 * C_2)) (1 / (4 * ip.rp.fc.fb.C_z + 1)))
  have hc_q_eff : 0 < c_q_eff := lt_min hc_q (lt_min (by positivity) (by have := ip.rp.fc.fb.hC_z_pos; positivity))
  let c_q_s := c_q_eff / 10
  have hc_q_s : 0 < c_q_s := by positivity
  let K_b := 2 * C_1 * (6 / 5 : ℝ) + C_quad * (gp.C_v * (6 / 5 : ℝ) * c_q +
    (6 / 5 : ℝ) * c_q + (2 * (6 / 5 : ℝ) + 2) + (6 / 5 : ℝ)) + 1
  have hK_b : 0 < K_b := by have := gp.hC_v_pos; positivity
  let r_min := min r_G2 (min r_F (min (ip.rp.V_red / 2) (min (ip.rp.Z_red / 2) (min gp.A_g 1))))
  have hr_min : 0 < r_min :=
    lt_min hr_G2 (lt_min hr_F (lt_min (half_pos ip.rp.hV_red_pos)
      (lt_min (half_pos ip.rp.hZ_red_pos) (lt_min gp.hA_pos one_pos))))
  let K_v := (11 / 10 : ℝ) + 2 * c_q_s + 1 / 10 + 1 / (8 * ip.rp.fc.fb.C_z + 1)
  let K_U := 2 + 2 * gp.C_v * K_v + 2 * c_r
  let b_strip := min ip.rp.b_max (min (b_lo / 2)
    (min ((1 / (40 * K_b)) ^ 2)
    (min (r_min / (4 * K_v))
    (min ((r_min / (8 * K_U)) ^ 2)
    (min (1 / (16 * ip.rp.fc.fb.C_z + 2))
      ((ip.rp.A_red / 4) ^ 2))))))
  have hb_strip : 0 < b_strip := by
    have := ip.rp.hb_max_pos; have := ip.rp.fc.fb.hC_z_pos; have := gp.hC_v_pos; have := ip.rp.hA_red_pos
    positivity
  refine ⟨b_strip, hb_strip, min_le_left _ _, c_r, hc_r, c_q_s, hc_q_s, K_du_const ip, K_du_const_pos ip, ?_⟩
  intro b hb
  have hb_pos : 0 < b := hb.1
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hb_max : b < ip.rp.b_max := lt_of_lt_of_le hb.2 (min_le_left _ _)
  have hb_blo : (6 / 5 : ℝ) * b < b_lo := by
    have h : b < b_lo / 2 := lt_of_lt_of_le hb.2 ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h, hb_lo]
  have hsmall_b : (2 * C_1 * (6 / 5 : ℝ) + C_quad * (gp.C_v * (6 / 5 : ℝ) * c_q +
      (6 / 5 : ℝ) * c_q + (2 * (6 / 5 : ℝ) + 2) + (6 / 5 : ℝ))) * Real.sqrt b ≤ (1 / 40 : ℝ) := by
    have hb_s : b < (1 / (40 * K_b)) ^ 2 :=
      lt_of_lt_of_le hb.2 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hsb_le : Real.sqrt b ≤ 1 / (40 * K_b) :=
      (Real.sqrt_le_sqrt hb_s.le).trans_eq (Real.sqrt_sq (by positivity))
    calc _ ≤ K_b * Real.sqrt b := mul_le_mul_of_nonneg_right (by dsimp only [K_b]; linarith only []) hsb.le
      _ ≤ K_b * (1 / (40 * K_b)) := mul_le_mul_of_nonneg_left hsb_le hK_b.le
      _ = 1 / 40 := by field_simp [hK_b.ne']
  have hsmall_b1 : 2 * C_1 * (6 / 5 : ℝ) * Real.sqrt b ≤ (1 / 40 : ℝ) := by
    have hC_nn : 0 ≤ C_quad * (gp.C_v * (6 / 5 : ℝ) * c_q + (6 / 5 : ℝ) * c_q + (2 * (6 / 5 : ℝ) + 2) + (6 / 5 : ℝ)) := by
      have := gp.hC_v_pos; positivity
    linarith only [hsmall_b, mul_nonneg hC_nn hsb.le]
  have hb_rmin : K_v * b < r_min / 2 := by
    have h : b < r_min / (4 * K_v) :=
      lt_of_lt_of_le hb.2 ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hKv : 0 < K_v := by have := ip.rp.fc.fb.hC_z_pos; positivity
    calc K_v * b < K_v * (r_min / (4 * K_v)) := mul_lt_mul_of_pos_left h hKv
      _ = r_min / 4 := by field_simp [hKv.ne']
      _ < r_min / 2 := by linarith only [hr_min]
  have hsb_rmin : K_U * Real.sqrt b < r_min / 4 := by
    have h : b < (r_min / (8 * K_U)) ^ 2 :=
      lt_of_lt_of_le hb.2 ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
    have hKU_p : 0 < K_U := by
      have := gp.hC_v_pos; have := ip.rp.fc.fb.hC_z_pos; dsimp only [K_U, K_v]; positivity
    have hsb_lt : Real.sqrt b < r_min / (8 * K_U) :=
      (Real.sqrt_lt_sqrt hb_pos.le h).trans_eq (Real.sqrt_sq (by positivity))
    calc K_U * Real.sqrt b < K_U * (r_min / (8 * K_U)) := mul_lt_mul_of_pos_left hsb_lt hKU_p
      _ = r_min / 8 := by field_simp [hKU_p.ne']
      _ < r_min / 4 := by linarith only [hr_min]
  have hb_1 : b ≤ 1 := by
    have h1 : r_min ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hcz : 0 ≤ 1 / (8 * ip.rp.fc.fb.C_z + 1) := by have := ip.rp.fc.fb.hC_z_pos; positivity
    have hKv1 : 1 ≤ K_v := by dsimp only [K_v]; linarith only [hc_q_s, hcz]
    linarith only [hb_rmin, h1, mul_le_mul_of_nonneg_right hKv1 hb_pos.le]
  let C_w := (ip.C_Fe + K_du_const ip / Real.sqrt b) / Real.sqrt b
  let L_sl := ip.rp.C_slow_L / Real.sqrt (b / 4)
  let C_v := Real.exp (L_sl * (b / 2)) *
    ((b / 2) * (ip.C_Ge + ip.L_G_e * C_w) + (ip.L_G_e / Real.sqrt b) * (c_r * Real.sqrt b))
  have hCw_pos : 0 < C_w := by have := ip.hC_Fe_pos; have := K_du_const_pos ip; positivity
  have hCv_pos : 0 < C_v := by
    have := ip.hC_Ge_pos; have := ip.hL_G_e_ge; have := Real.exp_pos (L_sl * (b / 2))
    dsimp only [C_v]; positivity
  let δ_v := min (b / 16) (min (c_q_s * b) (b / (32 * ip.rp.fc.fb.C_z + 1)))
  have hδ_v : 0 < δ_v := by have := ip.rp.fc.fb.hC_z_pos; positivity
  let e_strip := min ip.e_safe (min (c_r * Real.sqrt b / (2 * C_w)) (δ_v / (2 * C_v)))
  have he_strip : 0 < e_strip := lt_min ip.he_safe_pos (lt_min (by positivity) (by positivity))
  refine ⟨e_strip, he_strip, min_le_left _ _, fun n {e T} {u₀ v₀} {u v} {r_orb}
    hred hr_T hred_dom he hT hTe hmu hmv hinit => ?_⟩
  let g := buildChart ip.rp.fc n
  have he_safe : e ∈ Ioo 0 ip.e_safe := ⟨he.1, lt_of_lt_of_le he.2 (min_le_left _ _)⟩
  have hCw_e : C_w * e < c_r * Real.sqrt b / 2 := by
    have he1 : e < c_r * Real.sqrt b / (2 * C_w) := lt_of_lt_of_le he.2 ((min_le_right _ _).trans (min_le_left _ _))
    have := (lt_div_iff₀ (by positivity : 0 < 2 * C_w)).mp he1; linarith only [this]
  have hCv_e : C_v * e < δ_v / 2 := by
    have he2 : e < δ_v / (2 * C_v) := lt_of_lt_of_le he.2 ((min_le_right _ _).trans (min_le_right _ _))
    have := (lt_div_iff₀ (by positivity : 0 < 2 * C_v)).mp he2; linarith only [this]
  have hrm_G2 : r_min ≤ r_G2 := min_le_left _ _
  have hrm_F : r_min ≤ r_F := (min_le_right _ _).trans (min_le_left _ _)
  have hrm_V : r_min ≤ ip.rp.V_red / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrm_Z : r_min ≤ ip.rp.Z_red / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrm_A : r_min ≤ gp.A_g := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hv_props : ∀ t ∈ Icc 0 T, ‖v t - r_orb.path (e * t)‖ ≤ δ_v →
      ‖u t - g.lower (v t)‖ ≤ 2 * c_r * Real.sqrt b → _ := fun t ht hdv hdw =>
    strip_boot_props ip n hr_G2_le hr_F_le hC_1 hC_2 hc_q hc_q_eff rfl (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
      hc_r rfl rfl hr_min hrm_G2 hrm_F hrm_V hrm_Z hrm_A hb_pos hb_1 hb_blo hsmall_b1 hb_rmin hsb_rmin
      (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
      hlow_ap (hmv.2.2 t ht).1
      (hred_dom (e * t) ⟨mul_nonneg he.1.le ht.1, (mul_le_mul_of_nonneg_left ht.2 he.1.le).trans hTe⟩)
      hdv hdw
  have hrun_on : ∀ t_1 ∈ Icc 0 T,
      (∀ t ∈ Icc 0 t_1, ‖v t - r_orb.path (e * t)‖ ≤ δ_v ∧ ‖u t - g.lower (v t)‖ ≤ 2 * c_r * Real.sqrt b) →
      ∀ t ∈ Icc 0 t_1,
        ‖u t - g.lower (v t)‖ ≤ Real.exp (-Real.sqrt b * t) * ‖u₀ - g.lower v₀‖ + C_w * e ∧
        ‖v t - r_orb.path (e * t)‖ ≤ C_v * e := fun t_1 ht_1 hok =>
    strip_boot_run_on ip n hr_G2_le hC_quad hC_1 hC_2 hc_q rfl hF_sh hlow_ap hb_pos hb_max hb_blo
      hsmall_b hred hr_T hred_dom he_safe hT hTe hmu hmv hinit ht_1
      (fun t ht => hv_props t ⟨ht.1, ht.2.trans ht_1.2⟩ (hok t ht).1 (hok t ht).2)
      (fun t ht => (hok t ht).2)
  have hU_cont : ∀ t_s ∈ Icc 0 T, onLower p n g (v t_s) → b / 4 ≤ g.height (v t_s) →
      ‖v t_s‖ < gp.R_g → ContinuousWithinAt (fun s => g.lower (v s)) (Icc 0 T) t_s := by
    intro t_s hts_I hon hh hv_R
    have hlow_c : ContinuousWithinAt (fun s => g.low (v s)) (Icc 0 T) t_s :=
      (hon.2.2.2.2.2.2 (by linarith only [hh, hb_pos])).2.1.continuousAt.comp_continuousWithinAt (hmv.2.1 t_s hts_I)
    exact ContinuousAt.comp_continuousWithinAt
      (g := fun q : ℝ × X => g.U q.1 q.2) (f := fun s : ℝ => (g.low (v s), v s))
      (contDiffAt_graphU_five hL gp n (g.low (v t_s)) hv_R).continuousAt
      (hlow_c.prodMk (hmv.2.1 t_s hts_I))
  have hall_ok : ∀ t ∈ Icc 0 T, ‖v t - r_orb.path (e * t)‖ ≤ δ_v ∧ ‖u t - g.lower (v t)‖ ≤ 2 * c_r * Real.sqrt b := by
    let bad : Set ℝ := {t ∈ Icc 0 T | δ_v ≤ ‖v t - r_orb.path (e * t)‖ ∨ 2 * c_r * Real.sqrt b ≤ ‖u t - g.lower (v t)‖}
    by_contra hnot; push Not at hnot
    obtain ⟨t_bad, ht_bad, hbad_p⟩ := hnot
    have hbad_ne : bad.Nonempty :=
      ⟨t_bad, ht_bad, by by_cases h1 : ‖v t_bad - r_orb.path (e * t_bad)‖ ≤ δ_v
                         · right; exact (hbad_p h1).le
                         · left; exact (lt_of_not_ge h1).le⟩
    have hbad_bdd : BddBelow bad := ⟨0, fun _ ht => ht.1.1⟩
    set t_s := sInf bad
    have hts_I : t_s ∈ Icc 0 T := ⟨le_csInf hbad_ne fun _ ht => ht.1.1,
      (csInf_le hbad_bdd (Classical.choose_spec hbad_ne)).trans (Classical.choose_spec hbad_ne).1.2⟩
    have hp0 : r_orb.path 0 = v₀ := by
      have h0 : proj n (v 0) = v 0 := (hmv.2.2 0 ⟨le_rfl, hT.le⟩).1
      rw [hmv.1] at h0; rw [hred.2.1.1, h0]
    have hok_lt : ∀ t ∈ Icc 0 t_s, ‖v t - r_orb.path (e * t)‖ ≤ δ_v ∧ ‖u t - g.lower (v t)‖ ≤ 2 * c_r * Real.sqrt b := by
      intro t ht
      by_cases ht_eq : t = t_s
      · rw [ht_eq]
        by_cases hts0 : t_s = 0
        · rw [hts0, mul_zero, hmu.1, hmv.1, hp0, sub_self, norm_zero]
          exact ⟨hδ_v.le, by linarith only [hinit, mul_nonneg hc_r.le hsb.le]⟩
        · have hts_pos : 0 < t_s := lt_of_le_of_ne hts_I.1 (Ne.symm hts0)
          have hlt_ok : ∀ s ∈ Ico 0 t_s, ‖v s - r_orb.path (e * s)‖ < δ_v ∧ ‖u s - g.lower (v s)‖ < 2 * c_r * Real.sqrt b :=
            fun s hs => by
              by_contra hn; push Not at hn
              have hmem : s ∈ bad := ⟨⟨hs.1, hs.2.le.trans hts_I.2⟩,
                by by_cases h1 : ‖v s - r_orb.path (e * s)‖ < δ_v
                   · right; exact hn h1
                   · left; exact le_of_not_gt h1⟩
              exact absurd (csInf_le hbad_bdd hmem) (not_le_of_gt hs.2)
          have : (𝓝[Ico 0 t_s] t_s).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hts_pos]; infer_instance
          have hv_c : ContinuousWithinAt (fun s => ‖v s - r_orb.path (e * s)‖) (Icc 0 T) t_s :=
            ((hmv.2.1 t_s hts_I).sub ((hred.2.1.2.1.comp (continuous_const.mul continuous_id).continuousOn
              fun s (hs : s ∈ Icc 0 T) => ⟨mul_nonneg he.1.le hs.1, (mul_le_mul_of_nonneg_left hs.2 he.1.le).trans (hTe.trans hr_T)⟩) t_s hts_I)).norm
          have hsub_co : Ico 0 t_s ⊆ Icc 0 T := fun _ hs => ⟨hs.1, hs.2.le.trans hts_I.2⟩
          have hdv_ts : ‖v t_s - r_orb.path (e * t_s)‖ ≤ δ_v := by
            refine le_of_tendsto (hv_c.mono_left (nhdsWithin_mono _ hsub_co)) ?_
            rw [nhdsWithin_Ico_eq_nhdsLT hts_pos]
            filter_upwards [Ioo_mem_nhdsLT hts_pos] with s hs
            exact (hlt_ok s ⟨hs.1.le, hs.2⟩).1.le
          have hon_ts := strip_boot_onLower ip n hb_pos rfl hc_q_s hb_rmin hrm_V hrm_Z
            (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
            (hmv.2.2 t_s hts_I).1
            (hred_dom (e * t_s) ⟨mul_nonneg he.1.le hts_I.1, (mul_le_mul_of_nonneg_left hts_I.2 he.1.le).trans hTe⟩)
            hdv_ts
          have hv_R_ts : ‖v t_s‖ < gp.R_g := by
            linarith only [hon_ts.2.2.2.2.1, ip.rp.hV_red_le_Vc, ip.rp.fc.hV_eq, ip.rp.fc.fb.hV₀_pos, ip.rp.fc.fb.hV₀_le, gp.hV_le_R]
          have hdw_c : ContinuousWithinAt (fun s => ‖u s - g.lower (v s)‖) (Icc 0 T) t_s :=
            ((hmu.2.1 t_s hts_I).sub (hU_cont t_s hts_I hon_ts.2.2.2.2.2.2.1 hon_ts.2.2.2.2.2.2.2.1 hv_R_ts)).norm
          have hdw_ts : ‖u t_s - g.lower (v t_s)‖ ≤ 2 * c_r * Real.sqrt b := by
            refine le_of_tendsto (hdw_c.mono_left (nhdsWithin_mono _ hsub_co)) ?_
            rw [nhdsWithin_Ico_eq_nhdsLT hts_pos]
            filter_upwards [Ioo_mem_nhdsLT hts_pos] with s hs
            exact (hlt_ok s ⟨hs.1.le, hs.2⟩).2.le
          exact ⟨hdv_ts, hdw_ts⟩
      · have hlt : t < t_s := lt_of_le_of_ne ht.2 ht_eq
        by_contra hn; push Not at hn
        have hmem : t ∈ bad := ⟨⟨ht.1, ht.2.trans hts_I.2⟩,
          by by_cases h1 : ‖v t - r_orb.path (e * t)‖ ≤ δ_v
             · right; exact (hn h1).le
             · left; exact (lt_of_not_ge h1).le⟩
        exact absurd (csInf_le hbad_bdd hmem) (not_le_of_gt hlt)
    have hstr := hrun_on t_s hts_I hok_lt t_s (right_mem_Icc.mpr hts_I.1)
    have hdv_st : ‖v t_s - r_orb.path (e * t_s)‖ < δ_v := by linarith only [hstr.2, hCv_e, hδ_v]
    have hdw_st : ‖u t_s - g.lower (v t_s)‖ < 2 * c_r * Real.sqrt b := by
      have hexp1 : Real.exp (-Real.sqrt b * t_s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hsb, hts_I.1])
      linarith only [hstr.1, hCw_e, mul_le_mul_of_nonneg_right hexp1 (norm_nonneg (u₀ - g.lower v₀)), hinit, mul_pos hc_r hsb]
    have hon_ts := strip_boot_onLower ip n hb_pos rfl hc_q_s hb_rmin hrm_V hrm_Z
      (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
      (hmv.2.2 t_s hts_I).1
      (hred_dom (e * t_s) ⟨mul_nonneg he.1.le hts_I.1, (mul_le_mul_of_nonneg_left hts_I.2 he.1.le).trans hTe⟩)
      hdv_st.le
    have hv_R_ts : ‖v t_s‖ < gp.R_g := by
      linarith only [hon_ts.2.2.2.2.1, ip.rp.hV_red_le_Vc, ip.rp.fc.hV_eq, ip.rp.fc.fb.hV₀_pos, ip.rp.fc.fb.hV₀_le, gp.hV_le_R]
    have h1_c : ContinuousWithinAt (fun s => ‖v s - r_orb.path (e * s)‖) (Icc 0 T) t_s :=
      ((hmv.2.1 t_s hts_I).sub ((hred.2.1.2.1.comp (continuous_const.mul continuous_id).continuousOn
        fun s (hs : s ∈ Icc 0 T) => ⟨mul_nonneg he.1.le hs.1, (mul_le_mul_of_nonneg_left hs.2 he.1.le).trans (hTe.trans hr_T)⟩) t_s hts_I)).norm
    have h2_c : ContinuousWithinAt (fun s => ‖u s - g.lower (v s)‖) (Icc 0 T) t_s :=
      ((hmu.2.1 t_s hts_I).sub (hU_cont t_s hts_I hon_ts.2.2.2.2.2.2.1 hon_ts.2.2.2.2.2.2.2.1 hv_R_ts)).norm
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp
        ((h1_c.eventually (gt_mem_nhds hdv_st)).and (h2_c.eventually (gt_mem_nhds hdw_st))))
    have hlb : t_s + η ≤ sInf bad := le_csInf hbad_ne fun s hs => by
      by_contra hlt; push Not at hlt
      have hge : t_s ≤ s := csInf_le hbad_bdd hs
      have hd : dist s t_s < η := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith only [hlt]
      obtain ⟨h1, h2⟩ := hball hd hs.1
      rcases hs.2 with h | h <;> linarith only [h, h1, h2]
    linarith only [hlb, hη]
  have hres := hrun_on T ⟨hT.le, le_rfl⟩ hall_ok
  dsimp only
  intro t ht
  have hp := hv_props t ht (hall_ok t ht).1 (hall_ok t ht).2
  have hr := hres t ht
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hr.1, hr.2⟩

end FoldExit.Incoming
