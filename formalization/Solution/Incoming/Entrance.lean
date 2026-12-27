module

public import Solution.Incoming.CoupledCont
public import Solution.Incoming.LagDynamics

public section

/-! # From the weighted entrance balls to the lower-branch strip

The entrance coefficients are downscaled once, before projecting. At the
homogeneous field the lower selector is independent of the projection.
-/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

lemma avg_project (n : ℕ) (w : X) : avg (proj n w) = avg w := by
  have h : n = 0 ∨ 0 < n := Nat.eq_zero_or_pos n
  simp only [avg, proj_apply, ite_eq_left h]

lemma avg_down {p : Model} (hh : 1 ≤ p.h) (w : X) : avg (down p w) = avg w := by
  rw [← downCLM_eq_down hh]
  unfold avg downCLM
  rw [diagCLM_apply, q_zero, Real.one_rpow, inv_one, one_mul]

lemma down_flat {p : Model} (hh : 1 ≤ p.h) (a : ℝ) : down p (flat a) = flat a := by
  rw [← downCLM_eq_down hh]
  ext j
  unfold downCLM
  rw [diagCLM_apply, flat_apply]
  by_cases hj : j = 0
  · simp [hj,q_zero]
  · simp [hj]

lemma down_distance {p : Model} (hh : 1 ≤ p.h) (u : X) (a : ℝ) :
    ‖down p u - flat a‖ ≤ ‖u - flat a‖ := by
  have h : ‖downCLM p hh‖ ≤ 1 := by unfold downCLM; apply norm_diagCLM_le
  have h' : downCLM p hh (flat a) = flat a := by rw [downCLM_eq_down, down_flat hh]
  have hm := (downCLM p hh).le_of_opNorm_le h (u - flat a)
  rwa [map_sub, h', downCLM_eq_down, one_mul] at hm

lemma projected_distance (n : ℕ) (u : X) (a : ℝ) :
    ‖proj n u - flat a‖ ≤ ‖u - flat a‖ := by
  have h := norm_proj_le n (u - flat a)
  rwa [← projCLM_eq_proj, map_sub, projCLM_eq_proj, projCLM_eq_proj, proj_flat] at h

lemma fluct_distance (u : X) (a : ℝ) : ‖Q u‖ ≤ ‖u - flat a‖ := by
  have h := norm_Q_le (u - flat a)
  have heq : Q (u - flat a) = Q u := by
    ext j
    simp only [Q_apply, lp.coeFn_sub, Pi.sub_apply, flat_apply]
    by_cases hj : j = 0 <;> simp [hj]
  rwa [heq] at h

lemma norm_mean_fluct (v : X) : ‖v‖ ≤ |avg v| + ‖Q v‖ := by
  have h := norm_add_le (flat (avg v)) (Q v)
  rwa [Spectral.norm_flat, Q, add_sub_cancel] at h

lemma box_projection {p : Model} (hh : 1 ≤ p.h) {B : Box} (n : ℕ)
    {x : Input} (hx : x ∈ ball p B) :
    let w := down p x.2
    let u := proj n (down p x.1)
    let v := proj n w
    avg w = B.b ∧ ‖w - flat B.b‖ ≤ B.δ ∧ avg v = B.b ∧
    ‖u - flat (center p B.b)‖ ≤ B.r ∧ ‖v - flat B.b‖ ≤ B.δ ∧
    ‖Q u‖ ≤ B.r ∧ ‖Q v‖ ≤ B.δ := by
  intro w u v
  have hw : avg w = B.b := (avg_down hh _).trans hx.1
  have hd := (down_distance hh _ _).trans hx.2.2
  have hu := (projected_distance n _ _).trans ((down_distance hh _ _).trans hx.2.1)
  have hv := (projected_distance n _ _).trans hd
  exact ⟨hw,hd,(avg_project _ _).trans hw,hu,hv,(fluct_distance _ _).trans hu,
    (fluct_distance _ _).trans hv⟩

lemma homogeneous_lower {p : Model} (rp : ReducedParams p) (n : ℕ)
    {b : ℝ} (hb : b ∈ Ioo 0 rp.b_max) :
    let g := buildChart rp.fc n
    onLower p n g (flat b) ∧ g.low (flat b) = center p b ∧ g.lower (flat b) = flat (center p b) := by
  intro g
  have hbV := hb.2.trans_le rp.hb_max_Vc
  have hbA := hb.2.trans_le rp.hb_max_Ac
  have hA : 2*Real.sqrt b < rp.fc.A_c := by
    have h := Real.sqrt_lt_sqrt hb.1.le hbA
    rw [Real.sqrt_sq (half_pos rp.fc.hA_pos).le] at h
    linarith only [h]
  have hv : b < rp.fc.V_c := by linarith only [hbV, rp.fc.hV_pos]
  obtain ⟨hroots,hcenter,_⟩ := roots_unique rp.fc hb.1 (lt_min hbV hbA)
  have hc : center p b ∈ roots p b := by rw [hroots]; exact mem_singleton _
  have hchart := chartOK_buildChart rp.fc n (B := ⟨b,0,0,0⟩) (max_lt rp.fc.hA_pos hA) hv
  have hq : Q (flat b) = 0 := by rw [Q,Spectral.avg_flat,sub_self]
  have hin : inside n g (flat b) := ⟨proj_flat _ _, by rwa [Spectral.norm_flat, abs_of_pos hb.1],
    by rw [hq, norm_zero]; exact hchart.2.2.1⟩
  have hneg : center p b < 0 := hcenter.2.trans (neg_neg_of_pos (half_pos (Real.sqrt_pos.mpr hb.1)))
  have ha : |center p b| < g.A := by
    rw [abs_of_neg hneg]
    change -center p b < rp.fc.A_c
    linarith only [hcenter.1,hA]
  have hi := (hchart.2.2.2.2.2.2 _ hin _ ha).1
  have hU : g.U (center p b) (flat b) = flat (center p b) := hi.2.2.1 hq
  have hsafe : safe p 0 (flat (center p b)) (flat b) := hU ▸ hi.2.2.2.1
  have hsp : speed p n g (center p b) (flat b) = 0 := by
    unfold speed
    rw [hU, avg_F_flat_eq rp.fc.fb.hL n _ _ hsafe, hc.2]
  have hle : center p b ≤ g.fold (Q (flat b)) := by
    rw [hq, show g.fold 0 = 0 from hchart.2.2.2.1]
    exact hneg.le
  obtain ⟨hl, hon⟩ := branch_buildChart rp.fc n _ hin _ ha hle hsp
  exact ⟨hon,hl,by unfold Chart.lower; rw [show g.low (flat b) = _ from hl, hU]⟩

lemma initial_lower_distance {p : Model} (ip : IncomingParams p) (n : ℕ) {b : ℝ}
    (hb : b ∈ Ioo 0 ip.rp.b_max) (hb' : b < ip.R_inc)
    {u v : X} (hv : ‖v‖ < ip.R_inc) (hon : onLower p n (buildChart ip.rp.fc n) v) :
    let g := buildChart ip.rp.fc n
    ‖u - g.lower v‖ ≤ ‖u - flat (center p b)‖ +
      ((5/4 : ℝ) * (Real.sqrt (12/5 * (1 + 2 * ip.rp.fc.fb.C_z)) * Real.sqrt ‖v - flat b‖) +
        ip.rp.fc.fb.gp.C_v * ‖v - flat b‖) := by
  intro g
  obtain ⟨h0,hl,hu⟩ := homogeneous_lower ip.rp n hb
  have h1 := low_holder_half ip.rp.fc n hon h0
  have h2 := chart_U_lip_mean ip n hv (g.low v) (g.low (flat b))
  have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 5/4))
  have hR : ip.R_inc ≤ ip.rp.fc.fb.gp.R_g := by
    linarith only [ip.hR_inc_le_V, ip.rp.hV_red_le_Vc, ip.rp.fc.hV_eq,
      ip.rp.fc.fb.hV₀_pos, ip.rp.fc.fb.hV₀_le, ip.rp.fc.fb.gp.hV_le_R]
  have hf : ‖flat b‖ < ip.rp.fc.fb.gp.R_g := by
    rw [Spectral.norm_flat, abs_of_pos hb.1]; exact hb'.trans_le hR
  have h4 : ‖g.U (g.low (flat b)) v - g.U (g.low (flat b)) (flat b)‖ ≤
      ip.rp.fc.fb.gp.C_v * ‖v - flat b‖ := by
    rw [Chart.U, Chart.U, add_sub_add_left_eq_sub]
    exact graphFluct_lipschitz_v ip.rp.fc.fb.hL ip.rp.fc.fb.gp n _ (hv.trans_le hR) hf
  refine (norm_sub_le_norm_sub_add_norm_sub _ (flat (center p b)) _).trans (add_le_add le_rfl ?_)
  rw [norm_sub_rev, ← show g.lower (flat b) = _ from hu]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g.U (g.low (flat b)) v) _).trans (add_le_add h3 h4)

end FoldExit.Incoming
