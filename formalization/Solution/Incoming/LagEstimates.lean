module

public import Solution.Incoming.LagScales
public import Solution.Incoming.LagCorrection

@[expose] public section

/-! # Uniform estimates for the coupled incoming leg

All constants are chosen before the projection and the input fields.
The short-time bounds provide the initial discrepancies at s and the
transverse bound Yε. There is no assumption of slow tracking after s.
-/

noncomputable section
open Set Filter Topology
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

def slowLip {p : Model} (ip : IncomingParams p) :=
  ip.rp.C_slow_L / Real.sqrt (1/8)

lemma slowLip_pos {p : Model} (ip : IncomingParams p) : 0 < slowLip ip := by
  unfold slowLip
  rw [ip.rp.hC_slow_L_eq]
  have := ip.rp.hL_G_ge
  have := ip.rp.fc.fb.gp.hC_v_pos
  have := ip.rp.fc.fb.hC_z_pos
  positivity

/-- The constants for the incoming comparison, in order of use.
I and Y bound the initial discrepancies and the transverse error. -/
structure LagConstants {p : Model} (ip : IncomingParams p) (D : LagBall ip)
    (J : LagRates) (I Y : ℝ) where
  L : ℝ
  K : ℝ
  W : ℝ
  P : ℝ
  M : ℝ
  hI : 0 ≤ I
  hY : 0 ≤ Y
  hL : 0 ≤ L
  hK : 0 < K
  hW : 0 ≤ W
  hP : 0 ≤ P
  hM : 1 ≤ M
  hforcing : ip.C_Fe + ip.L_F_e * Y + D.L + J.D ≤ L
  hrestoring : L + 1 < J.c * K
  hstart : I < K
  hfast : Y + (5/4 : ℝ) * K ≤ W
  hslow : P = Real.exp (2 * slowLip ip) * (I + (ip.C_Ge + ip.L_G_e * W))
  hinit : I ≤ P
  hsmall : L * K^2 ≤ M
  hgap : 2*P < M * J.δ

def lagConstants {p : Model} (ip : IncomingParams p) (D : LagBall ip)
    (J : LagRates) {I Y : ℝ} (hI : 0 ≤ I) (hY : 0 ≤ Y) : LagConstants ip D J I Y := by
  have hc := J.hc
  have hδ := J.hδ
  have hf := ip.hC_Fe_pos
  have hg := ip.hC_Ge_pos
  have hF := ip.hL_F_e_ge
  have hG := ip.hL_G_e_ge
  have hDL := D.hL
  have hJD := J.hD
  let L := ip.C_Fe + ip.L_F_e * Y + D.L + J.D
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let K := I + (L + 2) / J.c
  have hK : 0 < K := by dsimp only [K]; positivity
  let W := Y + (5/4 : ℝ)*K
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  let B := ip.C_Ge + ip.L_G_e * W
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let P := Real.exp (2*slowLip ip) * (I+B)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  let M := 1 + L*K^2 + (2*P + 1) / J.δ
  have hm : 0 ≤ L*K^2 := by positivity
  have hd : 0 ≤ (2*P + 1) / J.δ := by positivity
  refine ⟨L,K,W,P,M,hI,hY,hL,hK,hW,hP,by dsimp only [M]; linarith only [hm,hd],
    le_rfl, ?_, ?_, le_rfl, rfl, ?_, by dsimp only [M]; linarith only [hd], ?_⟩
  · dsimp only [K]
    rw [mul_add, mul_div_cancel₀ _ hc.ne']
    linarith only [mul_nonneg hc.le hI]
  · exact lt_add_of_pos_right _ (by positivity)
  · have hl := Real.one_le_exp (show 0 ≤ 2*slowLip ip from mul_nonneg (by norm_num) (slowLip_pos ip).le)
    exact (le_add_of_nonneg_right hB).trans (le_mul_of_one_le_left (add_nonneg hI hB) hl)
  · dsimp only [M]; rw [add_mul, div_mul_cancel₀ _ hδ.ne']
    linarith only [mul_nonneg (add_nonneg zero_le_one hm) hδ.le]

/-- A portion of a safe coupled trajectory, starting inside the initial
strip. The transverse estimate comes from the fast spectral gap. -/
structure LagRun {p : Model} (ip : IncomingParams p) (D : LagBall ip)
    (n : ℕ) (b e s t I Y : ℝ) (z : Contact) (u v : ℝ → X) : Prop where
  he : e ∈ Ioc 0 ip.e_safe
  hs : 0 < s
  hst : s ≤ t
  hstart : b/4 ≤ e*s
  htime : z.T-e*s ≤ 1
  fast : mild p n 1 0 (Icc 0 t) (u 0) (fun x => F p n e (u x) (v x)) u
  slow : mild p n e 0 (Icc 0 t) (v 0) (fun x => e • G p n e (u x) (v x)) v
  red : mild p n 1 0 (Icc 0 z.T) (z.path 0)
    (fun θ => FoldExit.slow p n (buildChart ip.rp.fc n) (z.path θ)) z.path
  bounds : ∀ x ∈ Icc 0 t, ‖u x‖ < D.R ∧ ‖v x‖ < D.R
  transv : ∀ x ∈ Icc s t, ‖u x - (buildChart ip.rp.fc n).U (avg (u x)) (v x)‖ ≤ Y*e
  initLag : |lag (buildChart ip.rp.fc n) u v s| ≤ I*e
  initSlow : ‖v s - z.path (e*s)‖ ≤ I*e

section
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {J : LagRates}
    {n : ℕ} {b e s t I Y : ℝ} {z : Contact} {u v : ℝ → X}

lemma LagRun.inc (h : LagRun ip D n b e s t I Y z u v) (x : ℝ) (hx : x ∈ Icc 0 t) :
    ‖u x‖ < ip.R_inc ∧ ‖v x‖ < ip.R_inc :=
  ⟨(h.bounds x hx).1.trans_le D.hinc, (h.bounds x hx).2.trans_le D.hinc⟩

lemma LagRun.window (h : LagRun ip D n b e s t I Y z u v)
    (ht : 0 < z.T-e*t) {x : ℝ} (hx : x ∈ Icc s t) :
    e*x ∈ Ico (b/4) z.T ∧ z.T-e*x ∈ Ioc 0 1 := by
  have h1 := mul_le_mul_of_nonneg_left hx.1 h.he.1.le
  have h2 := mul_le_mul_of_nonneg_left hx.2 h.he.1.le
  exact ⟨⟨h.hstart.trans h1, h2.trans_lt (sub_pos.mp ht)⟩,
    ht.trans_le (sub_le_sub_left h2 _), (sub_le_sub_left h1 _).trans h.htime⟩

lemma LagRun.at_point (h : LagRun ip D n b e s t I Y z u v)
    (hz : RootTube ip D n b z J) (ht : 0 < z.T-e*t)
    {x : ℝ} (hx : x ∈ Icc s t) (hdist : ‖v x - z.path (e*x)‖ ≤ J.δ*(z.T-e*x)) :
    let g := buildChart ip.rp.fc n
    |g.low (v x)| < D.R ∧ MovingRoot ip n z J (z.T-e*x) e (u x) (v x) := by
  have hx0 : x ∈ Ioc 0 t := ⟨h.hs.trans_le hx.1,hx.2⟩
  have hx' := Ioc_subset_Icc_self hx0
  obtain ⟨V,hp,hl,_⟩ := coupled_v_strong_deriv ip n h.he.1 h.he.2 hx0 h.fast h.slow
    (fun y hy => (h.inc y hy).1) (fun y hy => (h.inc y hy).2)
  obtain ⟨hθ,hr⟩ := h.window ht hx
  exact hz.current _ hθ hr.2 ⟨h.he.1.le,h.he.2⟩ (h.inc x hx').1
    (h.bounds x hx').2 (h.slow.2.2 x hx').1 hdist hp hl

lemma LagRun.lag_ode (h : LagRun ip D n b e s t I Y z u v)
    (C : LagConstants ip D J I Y) (hz : RootTube ip D n b z J) (ht : 0 < z.T-e*t)
    {x : ℝ} (hx : x ∈ Icc s t) (hdist : ‖v x - z.path (e*x)‖ ≤ J.δ*(z.T-e*x)) :
    let g := buildChart ip.rp.fc n
    let ξ := lag g u v
    let r := z.T-e*x
    let a := damping p n g (v x)
    ∃ d m : ℝ, HasDerivWithinAt ξ d (Iic x) x ∧ J.c * Real.sqrt r ≤ a ∧
      |d + a * ξ x + e * m| ≤ (C.L - J.D) * (ξ x ^ 2 + e) ∧
      |m| ≤ J.D / Real.sqrt r ∧
      |m - Real.sqrt (ν p n g z / κ p n g z) / (2*Real.sqrt r)| ≤
        J.B * (1 + ‖v x - z.path (e*x)‖ / r ^ (3/2 : ℝ) + (‖u x - g.lower (v x)‖ + e) / Real.sqrt r) := by
  intro g ξ r a
  obtain ⟨hlo,hm⟩ := h.at_point hz ht hx hdist
  have hx0 : x ∈ Ioc 0 t := ⟨h.hs.trans_le hx.1,hx.2⟩
  have hx' := Ioc_subset_Icc_self hx0
  obtain ⟨hθ,hr⟩ := h.window ht hx
  have hpos := (div_pos hr.1 (by norm_num : (0 : ℝ) < 8)).trans_le hm.height
  obtain ⟨V,hp,hl,hd⟩ := lag_derivative ip n h.he hx0 h.fast h.slow h.inc hm.lower hpos
  obtain ⟨hco,hfine⟩ := hm.drift V hp hl
  rw [sub_sub_cancel] at hfine
  refine ⟨_,_,hd,hm.gap,?_,hco,hfine⟩
  obtain ⟨hu,hv⟩ := h.bounds x hx'
  have ha : |avg (u x)| < D.R := (lp.norm_apply_le_norm (by simp) (u x) 0).trans_lt hu
  have hF := lag_taylor ip n (he := ⟨h.he.1.le,h.he.2⟩) (hu.trans_le D.hinc)
    (hv.trans_le D.hinc) (D.graph n ha hv) (h.transv x hx) (D.taylor n hm.lower hlo ha hv)
  rw [add_right_comm _ (a * ξ x), sub_add_cancel]
  have hf : ip.C_Fe + ip.L_F_e * Y ≤ C.L - J.D := by linarith only [C.hforcing,D.hL,J.hD]
  have hL : D.L ≤ C.L - J.D := by
    linarith only [C.hforcing,ip.hC_Fe_pos,J.hD,mul_nonneg (zero_le_one.trans ip.hL_F_e_ge) C.hY]
  refine hF.trans ?_
  rw [mul_add (C.L - J.D), add_comm ((C.L - J.D) * _)]
  exact add_le_add (mul_le_mul_of_nonneg_right hf h.he.1.le)
    (mul_le_mul_of_nonneg_right hL (sq_nonneg _))

private lemma lag_rough_force {d a ξ e r m L D : ℝ}
    (he : 0 < e) (hr : r ∈ Ioc (0:ℝ) 1)
    (hD : 0 ≤ D) (hL : 0 ≤ L-D)
    (hd : |d + a*ξ + e*m| ≤ (L-D) * (ξ^2 + e)) (hm : |m| ≤ D / Real.sqrt r) :
    |d + a*ξ| ≤ L * (ξ^2 + e / Real.sqrt r) := by
  have hdiv := (le_div_iff₀ (Real.sqrt_pos.mpr hr.1)).mpr
    (mul_le_of_le_one_right he.le (Real.sqrt_le_one.mpr hr.2))
  have h1 := hd.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv) hL)
  have h2 : |e*m| ≤ D * (e / Real.sqrt r) := by
    rw [abs_mul, abs_of_pos he]
    exact (mul_le_mul_of_nonneg_left hm he.le).trans_eq (by ring)
  have htri := abs_sub (d + a*ξ + e*m) (e*m)
  rw [add_sub_cancel_right] at htri
  linarith only [htri, h1, h2, mul_nonneg hD (sq_nonneg ξ)]

lemma LagRun.rough (h : LagRun ip D n b e s t I Y z u v)
    (C : LagConstants ip D J I Y) (hz : RootTube ip D n b z J)
    (ht : C.M * η e ^ 2 ≤ z.T-e*t)
    {y : ℝ} (hy : y ∈ Icc s t)
    (hnear : ∀ x ∈ Icc s y, ‖v x - z.path (e*x)‖ ≤ J.δ*(z.T-e*x)) :
    let g := buildChart ip.rp.fc n
    |lag g u v y| < C.K * e / (z.T-e*y) ∧ ‖u y - g.lower (v y)‖ ≤ C.W * e / (z.T-e*y) := by
  intro g
  have he := h.he.1
  have ht0 := (overlap_scale he C.hM ht).1
  have hr := (h.window ht0 hy).2
  have hsub : Icc s y ⊆ Icc s t := Icc_subset_Icc_right hy.2
  have hsub' : Icc s y ⊆ Icc 0 t := hsub.trans (Icc_subset_Icc_left h.hs.le)
  have hcont : ContinuousOn (lag g u v) (Icc s y) := by
    apply lag_continuous (p := p) (n := n) (h.fast.2.1.mono hsub') (h.slow.2.1.mono hsub')
    intro x hx
    have hm := (h.at_point hz ht0 (hsub hx) (hnear x hx)).2
    exact ⟨hm.lower, (div_pos (h.window ht0 (hsub hx)).2.1 (by norm_num : (0 : ℝ) < 8)).trans_le hm.height⟩
  have h0 : |lag g u v s| < C.K * e / (z.T-e*y) := by
    have hke := mul_pos C.hK he
    exact (h.initLag.trans_lt (mul_lt_mul_of_pos_right C.hstart he)).trans_le
      ((le_div_iff₀ hr.1).mpr (mul_le_of_le_one_right hke.le hr.2))
  have hsm := (mul_le_mul_of_nonneg_right C.hsmall he.le).trans
    (overlap_scale he C.hM (ht.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hy.2 he.le) z.T))).2
  have hξ : |lag g u v y| < C.K * e / (z.T-e*y) := by
    refine lag_barrier hy.1 he hr.1 J.hc C.hL C.hrestoring hsm hcont h0 ?_
    intro x hx
    have hx' := Ioc_subset_Icc_self hx
    obtain ⟨d,m,hd,hgap,herr,hm,_⟩ := h.lag_ode C hz ht0 (hsub hx') (hnear x hx')
    have hL : 0 ≤ C.L - J.D := by
      linarith only [C.hforcing, ip.hC_Fe_pos, D.hL, mul_nonneg (zero_le_one.trans ip.hL_F_e_ge) C.hY]
    exact ⟨d,_,hd,hgap,lag_rough_force he (h.window ht0 (hsub hx')).2 J.hD.le hL herr hm⟩
  refine ⟨hξ, (norm_fast_lag ip n (h.inc y (hsub' (right_mem_Icc.mpr hy.1))).2).trans ?_⟩
  have hYe := (h.transv y hy).trans ((le_div_iff₀ hr.1).mpr
    (mul_le_of_le_one_right (mul_nonneg C.hY he.le) hr.2))
  refine (add_le_add hYe (mul_le_mul_of_nonneg_left hξ.le (by norm_num : (0 : ℝ) ≤ 5/4))).trans ?_
  rw [← mul_div_assoc, ← add_div, ← mul_assoc, ← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right C.hfast he.le) hr.1.le

lemma LagRun.source_error (h : LagRun ip D n b e s t I Y z u v)
    (C : LagConstants ip D J I Y) (hz : RootTube ip D n b z J)
    (ht : C.M * η e ^ 2 ≤ z.T-e*t) {x : ℝ} (hx : x ∈ Icc s t)
    (hnear : ∀ y ∈ Icc s x, ‖v y - z.path (e*y)‖ ≤ J.δ*(z.T-e*y)) :
    let g := buildChart ip.rp.fc n
    let r := z.T-e*x
    ‖G p n e (u x) (v x) - FoldExit.slow p n g (z.path (e*x))‖ ≤
      (ip.C_Ge + ip.L_G_e * C.W) * e / r + slowLip ip / Real.sqrt r * ‖v x - z.path (e*x)‖ := by
  intro g r
  have he := h.he.1
  have ht0 := (overlap_scale he C.hM ht).1
  obtain ⟨hθ,hr⟩ := h.window ht0 hx
  have hx' : x ∈ Icc 0 t := ⟨h.hs.le.trans hx.1,hx.2⟩
  obtain ⟨hu,hv⟩ := h.inc x hx'
  obtain ⟨hlo,hm⟩ := h.at_point hz ht0 hx (hnear x (right_mem_Icc.mpr hx.1))
  obtain ⟨hon,hw,ha,hh⟩ := hz.path _ hθ
  have hwi := hw.trans_le D.hinc
  have hlip : ‖FoldExit.slow p n g (v x) - FoldExit.slow p n g (z.path (e*x))‖ ≤
      slowLip ip / Real.sqrt r * ‖v x - z.path (e*x)‖ := by
    have h1 : 0 < r/8 := div_pos hr.1 (by norm_num)
    have h2 : r/8 ≤ 1 := by dsimp only [r]; linarith only [hr.2]
    have h3 : r/8 ≤ g.height (z.path (e*x)) := by dsimp only [g,r]; linarith only [hr.1,hh]
    have h4 := slow_lipschitz_away ip.rp n h1 h2 hm.lower hon
      (hv.trans_le ip.hR_inc_le_V) (hwi.trans_le ip.hR_inc_le_V)
      (((norm_Q_le _).trans_lt hv).trans_le ip.hR_inc_le_Z)
      (((norm_Q_le _).trans_lt hwi).trans_le ip.hR_inc_le_Z)
      (hlo.trans_le (D.hinc.trans ip.hR_inc_le_A)) (ha.trans_le (D.hinc.trans ip.hR_inc_le_A))
      hm.height h3
    unfold slowLip
    rw [div_div, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/8), show 1/8*r=r/8 by ring]
    exact h4
  refine (norm_sub_le_norm_sub_add_norm_sub _ (FoldExit.slow p n g (v x)) _).trans (add_le_add ?_ hlip)
  have h0 := ip.hG_e_lip n e ⟨he.le,h.he.2⟩ (u x) (v x) hu hv
  have hU : ‖g.lower (v x)‖ < ip.R_inc := D.graph n hlo (h.bounds x hx').2
  have h1 := ip.hG_lip n 0 ⟨le_rfl, ip.he_safe_pos.le⟩ (u x) (v x) (g.lower (v x)) (v x) hu hv hU hv
  rw [sub_self, norm_zero, max_eq_left (norm_nonneg _)] at h1
  have h2 := (h.rough C hz ht hx hnear).2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (G p n 0 (u x) (v x)) _).trans ?_
  rw [add_mul, add_div, mul_assoc, mul_div_assoc ip.L_G_e]
  exact add_le_add (h0.trans ((le_div_iff₀ hr.1).mpr
    (mul_le_of_le_one_right (mul_nonneg ip.hC_Ge_pos.le he.le) hr.2)))
    (h1.trans (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans ip.hL_G_e_ge)))

lemma LagRun.tracking (h : LagRun ip D n b e s t I Y z u v)
    (C : LagConstants ip D J I Y) (hz : RootTube ip D n b z J)
    (ht : C.M * η e ^ 2 ≤ z.T-e*t) :
    let g := buildChart ip.rp.fc n
    ∀ x ∈ Icc s t, let r := z.T-e*x
      ‖v x - z.path (e*x)‖ < J.δ*r ∧
      ‖v x - z.path (e*x)‖ ≤ C.P * e * (1 + |Real.log r|) ∧
      |lag g u v x| < C.K * e / r ∧ ‖u x - g.lower (v x)‖ ≤ C.W * e / r ∧
      onLower p n g (v x) ∧ 0 < g.height (v x) ∧ r/8 ≤ g.height (v x) ∧ g.height (v x) ≤ 3*r := by
  intro g
  have he := h.he.1
  have ht0 := (overlap_scale he C.hM ht).1
  have hmem : MapsTo (fun x => e*x) (Icc s t) (Icc 0 z.T) := fun x hx =>
    ⟨mul_nonneg he.le (h.hs.le.trans hx.1), (h.window ht0 hx).1.2.le⟩
  let E := fun x => ‖v x - z.path (e*x)‖
  have hE : ContinuousOn E (Icc s t) :=
    ((h.slow.2.1.mono (Icc_subset_Icc_left h.hs.le)).sub
      (h.red.2.1.comp (continuous_const.mul continuous_id).continuousOn hmem)).norm
  have hinit : E s ≤ C.P * e :=
    h.initSlow.trans (mul_le_mul_of_nonneg_right C.hinit he.le)
  have himp : ∀ y ∈ Icc s t, (∀ x ∈ Icc s y, E x ≤ J.δ * (z.T-e*x)) →
      E y ≤ C.P * e * (1 + |Real.log (z.T-e*y)|) := by
    intro y hy hnear
    rw [C.hslow]
    have hB := add_nonneg ip.hC_Ge_pos.le (mul_nonneg (zero_le_one.trans ip.hL_G_e_ge) C.hW)
    refine slow_displacement he h.hs.le hy.1 (h.window ht0 hy).2.1 h.htime C.hI hB (slowLip_pos ip).le
      (mild_mono h.slow (Icc_subset_Icc_right hy.2)) h.red h.initSlow ?_
    intro x hx
    exact h.source_error C hz ht ⟨hx.1,hx.2.trans hy.2⟩
      (fun w hw => hnear w ⟨hw.1,hw.2.trans hx.2⟩)
  have hstay := slow_bootstrap h.hst he C.hM ht h.htime C.hP C.hgap hE hinit himp
  intro x hx r
  have hnear := fun y (hy : y ∈ Icc s x) => (hstay y ⟨hy.1, hy.2.trans hx.2⟩).1.le
  obtain ⟨hξ,hu⟩ := h.rough C hz ht hx hnear
  have hm := (h.at_point hz ht0 hx (hstay x hx).1.le).2
  exact ⟨(hstay x hx).1, (hstay x hx).2, hξ, hu, hm.lower,
    (div_pos (h.window ht0 hx).2.1 (by norm_num : (0:ℝ) < 8)).trans_le hm.height,
    hm.height, hm.height_upper⟩

def LagConstants.remainder (C : LagConstants ip D J I Y) :=
  C.L * (C.K^2 + 1) + 1 + J.A * (1 + 2*C.P) + J.B * (2 + 2*C.P + C.W)

lemma LagConstants.remainder_pos (C : LagConstants ip D J I Y) : 0 < C.remainder := by
  have := C.hL
  have := C.hP
  have := J.hA
  have := J.hB
  have := C.hW
  unfold LagConstants.remainder
  positivity

private lemma continuous_lag_shift {T e k : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc s t)) (hk : 0 < k)
    (hr : ∀ x ∈ Icc s t, 0 < T-e*x) :
    ContinuousOn (fun x => f x + e / (4*k*(T-e*x))) (Icc s t) := by
  have hd : ContinuousOn (fun x => 4*k*(T-e*x)) (Icc s t) :=
    continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
  have hp : ∀ x ∈ Icc s t, 4*k*(T-e*x) ≠ 0 :=
    fun x hx => (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hk) (hr x hx)).ne'
  exact hf.add ((continuousOn_const (c := e)).div hd hp)

private lemma lag_initial_correction {k e ξ r₀ r d I Q c : ℝ}
    (he : 0 < e) (hr₀ : 0 < r₀) (hd : r₀ ≤ d) (hr : r ∈ Ioc (0:ℝ) 1)
    (hk1 : 1 ≤ 4*k) (hI : 0 ≤ I) (hQ : 0 < Q) (hc : 0 < c) (hξ : |ξ| ≤ I*e) :
    |ξ + e/(4*k*d)| < (I + 1/r₀ + (Q+1)/c) * ((e + e^2/r^2) / Real.sqrt r) := by
  have hsr := Real.sqrt_pos.mpr hr.1
  have hlarge : e ≤ (e + e^2/r^2) / Real.sqrt r := by
    rw [le_div_iff₀ hsr]
    exact (mul_le_of_le_one_right he.le (Real.sqrt_le_one.mpr hr.2)).trans
      (le_add_of_nonneg_right (by positivity))
  have hden : r₀ ≤ 4*k*d := hd.trans (le_mul_of_one_le_left (hr₀.le.trans hd) hk1)
  have hcorr : |e/(4*k*d)| ≤ 1/r₀ * e := by
    rw [abs_of_pos (div_pos he (hr₀.trans_le hden))]
    exact (div_le_div_of_nonneg_left he.le hr₀ hden).trans_eq (by ring)
  refine (abs_add_le _ _).trans_lt ((add_le_add hξ hcorr).trans_lt ?_)
  rw [← add_mul]
  exact (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (by positivity :
    0 < (Q+1)/c)) he).trans_le (mul_le_mul_of_nonneg_left hlarge (by positivity))

private lemma LagRun.corrected_ode (h : LagRun ip D n b e s t I Y z u v)
    (C : LagConstants ip D J I Y) (hz : RootTube ip D n b z J)
    (ht : C.M * η e ^ 2 ≤ z.T-e*t) {x : ℝ} (hx : x ∈ Icc s t) :
    let g := buildChart ip.rp.fc n
    let k := κ p n g z
    let r := z.T-e*x
    let Z := fun y => lag g u v y + e / (4*k*(z.T-e*y))
    ∃ d a : ℝ, HasDerivWithinAt Z d (Iic x) x ∧ J.c * Real.sqrt r ≤ a ∧
      |d + a * Z x| ≤ C.remainder * (e + e^2/r^2) := by
  intro g k r Z
  have he := h.he.1
  have ht0 := (overlap_scale he C.hM ht).1
  have hk1 : 1 ≤ 4*k := hz.k
  have hk : 0 < k := by linarith only [hk1]
  obtain ⟨hnear,hδ,hξ,hw,_⟩ := h.tracking C hz ht x hx
  obtain ⟨d,m,hd,hgap,herr,_,hm⟩ := h.lag_ode C hz ht0 hx hnear.le
  have ha := (h.at_point hz ht0 hx hnear.le).2.linear
  rw [sub_sub_cancel] at ha
  have hrx := (h.window ht0 hx).2
  refine ⟨d + e^2 / (4*k*r^2),damping p n g (v x),
    lag_correction_deriv hk hrx.1 hd,hgap,?_⟩
  have hb := herr.trans (mul_le_mul_of_nonneg_right (sub_le_self _ J.hD.le)
    (add_nonneg (sq_nonneg _) he.le))
  exact corrected_forcing hk1 hz.nu he hrx.1 hrx.2 C.hL C.hP C.hW J.hA.le J.hB.le
    hξ.le hδ hw ha hm hb

private lemma shifted_lag_bound {f : ℝ → ℝ} {k T Q c r₀ : ℝ}
    (hst : s ≤ t) (he : 0 < e) (hk1 : 1 ≤ 4*k) (hc : 0 < c)
    (hI : 0 ≤ I) (hQ : 0 < Q) (hr₀ : 0 < r₀) (hs₀ : r₀ ≤ T-e*s)
    (hw : ∀ x ∈ Icc s t, T-e*x ∈ Ioc 0 1)
    (hf : ContinuousOn f (Icc s t)) (hinit : |f s| ≤ I*e)
    (ho : ∀ x ∈ Icc s t, let r := T-e*x
      let Z := fun y => f y + e / (4*k*(T-e*y))
      ∃ d a : ℝ, HasDerivWithinAt Z d (Iic x) x ∧ c * Real.sqrt r ≤ a ∧
        |d + a * Z x| ≤ Q * (e + e^2/r^2)) :
    |f t + e / (4*k*(T-e*t))| ≤ (I + 1/r₀ + (Q+1)/c) *
      (e / Real.sqrt (T-e*t) + e^2 / (T-e*t) ^ (5/2 : ℝ)) := by
  have hk : 0 < k := by linarith only [hk1]
  have hK : Q < c * (I + 1/r₀ + (Q+1)/c) := by
    rw [mul_add, mul_div_cancel₀ _ hc.ne']
    linarith only [mul_nonneg hc.le (show 0 ≤ I + 1/r₀ by positivity)]
  have hr := hw t (right_mem_Icc.mpr hst)
  have hZ := continuous_lag_shift (T := T) (e := e) hf hk (fun x hx => (hw x hx).1)
  exact stable_lag_bound (T := T) (z := fun y => f y + e / (4*k*(T-e*y)))
    hst he hr.1 hc hQ.le hK hZ (lag_initial_correction he hr₀ hs₀ hr hk1 hI hQ hc hinit)
    (fun x hx => ho x (Ioc_subset_Icc_self hx))

private lemma LagRun.continuous_on_lag (h : LagRun ip D n b e s t I Y z u v)
    (C : LagConstants ip D J I Y) (hz : RootTube ip D n b z J)
    (ht : C.M * η e ^ 2 ≤ z.T-e*t) :
    ContinuousOn (lag (buildChart ip.rp.fc n) u v) (Icc s t) := by
  have hsub : Icc s t ⊆ Icc 0 t := Icc_subset_Icc_left h.hs.le
  apply lag_continuous (p := p) (n := n) (h.fast.2.1.mono hsub) (h.slow.2.1.mono hsub)
  intro x hx
  obtain ⟨_,_,_,_,hon,hh,_⟩ := h.tracking C hz ht x hx
  exact ⟨hon,hh⟩

/-- The first correction is uniform whenever the starting time stays
a fixed slow distance r₀ from the reduced contact. -/
theorem LagRun.leading (h : LagRun ip D n b e s t I Y z u v)
    (C : LagConstants ip D J I Y) (hz : RootTube ip D n b z J)
    (ht : C.M * η e ^ 2 ≤ z.T-e*t) {r₀ : ℝ} (hr₀ : 0 < r₀) (hs₀ : r₀ ≤ z.T-e*s) :
    let g := buildChart ip.rp.fc n
    let K := I + 1/r₀ + (C.remainder + 1)/J.c
    let r := z.T-e*t
    |lag g u v t + e / (4 * κ p n g z * r)| ≤
      K * (e / Real.sqrt r + e^2 / r ^ (5/2 : ℝ)) := by
  intro g K r
  have ht0 := (overlap_scale h.he.1 C.hM ht).1
  exact shifted_lag_bound (f := lag g u v) (k := κ p n g z) (T := z.T) (Q := C.remainder)
    (c := J.c) (I := I) h.hst h.he.1 hz.k J.hc C.hI C.remainder_pos hr₀ hs₀
    (fun _ hx => (h.window ht0 hx).2) (h.continuous_on_lag C hz ht) h.initLag
    (fun _ hx => h.corrected_ode C hz ht hx)

end
end FoldExit.Incoming
