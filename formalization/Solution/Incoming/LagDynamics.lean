module

public import Solution.Incoming.TrackingSpeed

@[expose] public section

/-! # The physical-time equation for the displacement from the lower branch

The quantity called `damping` is −Aₐ at the current lower root. The
sign in the lag equation is fixed by differentiating the moving root.
-/

noncomputable section
open Set Filter Topology
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

def lag (g : Chart) (u v : ℝ → X) (t : ℝ) : ℝ := avg (u t) - g.low (v t)

def damping (p : Model) (n : ℕ) (g : Chart) (v : X) : ℝ :=
  -deriv (fun a => speed p n g a v) (g.low v)

lemma lag_continuous {p : Model} {n : ℕ} {g : Chart} {u v : ℝ → X} {I : Set ℝ}
    (hu : ContinuousOn u I) (hv : ContinuousOn v I)
    (hl : ∀ t ∈ I, onLower p n g (v t) ∧ 0 < g.height (v t)) :
    ContinuousOn (lag g u v) I := by
  apply (avgCLM.continuous.comp_continuousOn hu).sub
  intro t ht
  obtain ⟨hon, hpos⟩ := hl t ht
  exact (hon.2.2.2.2.2.2 hpos).2.1.continuousAt.comp_continuousWithinAt (hv t ht)

lemma chart_U_lip_mean {p : Model} (ip : IncomingParams p) (n : ℕ)
    {v : X} (hv : ‖v‖ < ip.R_inc) (a b : ℝ) :
    let g := buildChart ip.rp.fc n
    ‖g.U a v - g.U b v‖ ≤ (5 / 4 : ℝ) * |a-b| := by
  intro g
  have hr : ‖v‖ < ip.rp.fc.fb.gp.R_g := by
    linarith only [hv, ip.hR_inc_le_V, ip.rp.hV_red_le_Vc, ip.rp.fc.hV_eq,
      ip.rp.fc.fb.hV₀_pos, ip.rp.fc.fb.hV₀_le, ip.rp.fc.fb.gp.hV_le_R]
  have hb : ‖g.fluct a v - g.fluct b v‖ ≤ (1/4 : ℝ) * |a-b| :=
    graphFluct_lipschitz_a ip.rp.fc.fb.hL ip.rp.fc.fb.gp n a b hr
  have hf : ‖flat a - flat b‖ = |a-b| := by
    change ‖Spectral.flatCLM a - Spectral.flatCLM b‖ = _
    rw [← map_sub]; exact Spectral.norm_flat _
  unfold Chart.U
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith only [hf, hb])

lemma norm_fast_lag {p : Model} (ip : IncomingParams p) (n : ℕ)
    {u v : X} (hv : ‖v‖ < ip.R_inc) :
    let g := buildChart ip.rp.fc n
    ‖u - g.lower v‖ ≤ ‖u - g.U (avg u) v‖ + (5 / 4 : ℝ) * |avg u - g.low v| := by
  intro g
  exact (norm_sub_le_norm_sub_add_norm_sub u (g.U (avg u) v) (g.lower v)).trans
    (add_le_add le_rfl (chart_U_lip_mean ip n hv _ _))

lemma avg_left_deriv {p : Model} {n : ℕ} {t T : ℝ} {u₀ : X} {u f : ℝ → X}
    (hu : mild p n 1 0 (Icc 0 T) u₀ f u) (hf : ContinuousOn f (Icc 0 T))
    (ht : t ∈ Ioc 0 T) :
    HasDerivWithinAt (fun r => avg (u r)) (avg (f t)) (Iic t) t := by
  have hcont : ContinuousOn (fun r => avg (f r)) (Icc 0 T) :=
    avgCLM.continuous.comp_continuousOn hf
  have hd := (hasDerivWithinAt_integral_Icc (ht.1.le.trans ht.2)
    hcont (Ioc_subset_Icc_self ht)).const_add (avg u₀)
  apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ (Icc_mem_nhdsLE_of_mem ht)
  exact hd.congr (fun r hr => avg_mild zero_le_one hr.1 hr hu)
    (avg_mild zero_le_one ht.1.le (Ioc_subset_Icc_self ht) hu)

/-- The exact lag derivative. The velocity is obtained from the slow
equation at positive times, including its diffusion part. -/
theorem lag_derivative {p : Model} (ip : IncomingParams p) (n : ℕ)
    {e t T : ℝ} {u₀ v₀ : X} {u v : ℝ → X}
    (he : e ∈ Ioc 0 ip.e_safe) (ht : t ∈ Ioc 0 T)
    (hu : mild p n 1 0 (Icc 0 T) u₀ (fun x => F p n e (u x) (v x)) u)
    (hv : mild p n e 0 (Icc 0 T) v₀ (fun x => e • G p n e (u x) (v x)) v)
    (hbd : ∀ x ∈ Icc 0 T, ‖u x‖ < ip.R_inc ∧ ‖v x‖ < ip.R_inc)
    {g : Chart} (hon : onLower p n g (v t)) (hH : 0 < g.height (v t)) :
    ∃ V : X, proj n V = V ∧ lap p (v t) (V - G p n e (u t) (v t)) ∧
      HasDerivWithinAt (lag g u v)
        (avg (F p n e (u t) (v t)) - e * fderiv ℝ g.low (v t) V) (Iic t) t := by
  obtain ⟨V, hp, hl, _, hV, _⟩ := coupled_v_strong_deriv ip n he.1 he.2 ht hu hv
    (fun x hx => (hbd x hx).1) (fun x hx => (hbd x hx).2)
  refine ⟨V, hp, hl, ?_⟩
  have hF : ContinuousOn (fun x => F p n e (u x) (v x)) (Icc 0 T) :=
    contOn_of_lip2 (f := F p n e) (one_pos.trans_le ip.hL_F_e_ge) hu.2.1 hv.2.1
      fun r hr s hs => ip.hF_lip n e ⟨he.1.le, he.2⟩ _ _ _ _
        (hbd r hr).1 (hbd r hr).2 (hbd s hs).1 (hbd s hs).2
  have hlow := ((hon.2.2.2.2.2.2 hH).2.1.differentiableAt (by norm_num)).hasFDerivAt
  have hd := (avg_left_deriv hu hF ht).sub (hlow.comp_hasDerivWithinAt t hV)
  rw [map_smul, smul_eq_mul] at hd
  exact hd

/-- The scalar error term before the moving-root contribution is removed. -/
lemma lag_taylor {p : Model} (ip : IncomingParams p) (n : ℕ)
    {e Y L : ℝ} {u v : X}
    (he : e ∈ Icc 0 ip.e_safe) (hu : ‖u‖ < ip.R_inc) (hv : ‖v‖ < ip.R_inc) :
    let g := buildChart ip.rp.fc n
    let ξ := avg u - g.low v
    ‖g.U (avg u) v‖ < ip.R_inc →
    ‖u - g.U (avg u) v‖ ≤ Y * e →
    |speed p n g (avg u) v - deriv (fun a => speed p n g a v) (g.low v) * ξ| ≤ L * ξ ^ 2 →
    |avg (F p n e u v) + damping p n g v * ξ| ≤
      (ip.C_Fe + ip.L_F_e * Y) * e + L * ξ ^ 2 := by
  intro g ξ hU hY ht
  have hd : ‖F p n e u v - F p n 0 (g.U (avg u) v) v‖ ≤
      (ip.C_Fe + ip.L_F_e * Y) * e := by
    have hl := ip.hF_lip n 0 ⟨le_rfl, ip.he_safe_pos.le⟩ u v (g.U (avg u) v) v hu hv hU hv
    rw [sub_self, norm_zero, max_eq_left (norm_nonneg _)] at hl
    rw [add_mul, mul_assoc]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F p n 0 u v) _).trans
      (add_le_add (ip.hF_e_lip n e he u v hu hv)
        (hl.trans (mul_le_mul_of_nonneg_left hY (zero_le_one.trans ip.hL_F_e_ge))))
  have hm : |avg (F p n e u v) - speed p n g (avg u) v| ≤ (ip.C_Fe + ip.L_F_e * Y) * e :=
    (lp.norm_apply_le_norm (by simp) (F p n e u v - F p n 0 (g.U (avg u) v) v) 0).trans hd
  rw [damping, neg_mul, ← sub_eq_add_neg, ← sub_add_sub_cancel _ (speed p n g (avg u) v)]
  exact (abs_add_le _ _).trans (add_le_add hm ht)

end FoldExit.Incoming
